module
public import SingleControl.ConeFinalResponse

/-! # Uniform approximation of strong endpoints for sampled effective inputs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g : Signals c T}
variable {σ : ℝ} {F₀ : ℝ → H Ω}
open SingleControl.Pulse
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] {ε : ℝ}

omit [T2Space P] in
private theorem compact_modulus {E J : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup J]
    (A : C(E,J)) {D G : P → E} (hc : Continuous D) (hg : Continuous G)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ p (d : E), ‖D p-d‖ < δ → ‖A (G p+D p)-A (G p+d)‖ < ε := by
  have h := (isCompact_range (hg.add hc)).uniformContinuousAt_of_continuousAt A
    (fun _ _ => A.continuous.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ,hδ,?_⟩
  intro p d he
  rw [← dist_eq_norm]
  have h₀ : dist (G p+D p) (G p+d) < δ := by
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    exact he
  exact hd h₀ (mem_range_self p)

/-- Use the common scalar trains and compare the strong endpoints
of the associated effective equations after an arbitrary positive
interval of free evolution. -/
theorem effective_endpoints (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hb : Bounded B M) (f : Lp (H Ω) 2 (time T))
    (hσ : 0 < σ) (hF : MemLp F₀ 2 (time σ))
    {D G : P → Signals c T} (hc : Continuous D) (hg : Continuous G)
    {q φ : ℝ → ℝ} (hd : ∀ p, ∀ᵐ t ∂time T, D p t ∈ (boundary (Inlet.ds c) q φ).carrier)
    {a : P → ℝ → ℝ} (ha : ∀ p, Control T T (a p)) (hε : 0 < ε) :
    ∃ (R : C(Signals c T,X Ω)) (m : ℕ) (A : Program P m) (u : Fin m → BoundaryData c),
      (∀ g, (∃ w U, ArcPath h l ν x B f g w U) ∧
        ∀ w U, ArcPath h l ν x B f g w U →
          (∃ a : EnergyVelocity Ω ν σ (U T) F₀, val Ω (R g) = a.U σ) ∧
          ∀ a : EnergyVelocity Ω ν σ (U T) F₀, val Ω (R g) = a.U σ) ∧
      (∀ j, 0 < A.base.A j) ∧
      (∀ j, ⇑(u j) =ᵐ[Inlet.ds c] fun y =>
        A.base.A j * φ y * (A.base.valid j).M (A.base.A j * q y)) ∧
      ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ hh : 0 < T/(n:ℝ),
        let b := fun p => a p + A.signals n 0 (T/n) hh p
        let d := Sampling.sampled (time T) A u 0 T n
        (∀ p, Control T T (b p)) ∧
        (∀ p, primitive (b p) T = primitive (a p) T) ∧
        (∀ p t, |primitive (b p) t - primitive (a p) t| < η) ∧
        Continuous d ∧ ∀ p, ‖R (G p + D p)-R (G p + d p)‖ < ε := by
  obtain ⟨R,hR⟩ := final_response h hT hν l hx hb f c hσ hF
  obtain ⟨δ,hδ,hclose⟩ := compact_modulus R hc hg hε
  obtain ⟨m,A,u,_,hA,hu,_,_,_,_,_,he⟩ :=
    effective_controls h hT hν l x M f hc hg hd ha hδ
  refine ⟨R,m,A,u,fun g => ⟨arc_exists h hν hT l hx hb f g,hR g⟩,hA,hu,?_⟩
  intro η hη
  filter_upwards [he η hη] with n hn
  obtain ⟨hh,hb',hi,hp,hc',hv⟩ := hn
  exact ⟨hh,hb',hi,hp,hc',fun p => hclose p _ (hv p).1⟩
end SingleControl.Cone.Rough
