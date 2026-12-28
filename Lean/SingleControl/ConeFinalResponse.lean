module
public import SingleControl.ConeFreeInterval
public import SingleControl.ConeEffective
public import Planar.FreeControl.Smoothing

/-! # Smoothing of nonlinear effective endpoints on an appended free interval -/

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

theorem ArcPath.tangent_endpoint (a : ArcPath h l ν x B f g w U) (hT : 0 ≤ T) :
    U T ∈ Solenoidal Ω :=
  Path.tangent (F := source (wallMap Ω T ν) f (wallSignal h c T g)+B w) a T ⟨hT,le_rfl⟩

theorem arc_response (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hb : Bounded B M) (f : Lp (H Ω) 2 (time T)) (c : Arcs Ω Γ) :
    ∃ A : C(Signals c T,Solenoidal Ω),
      ∀ g w U, ArcPath h l ν x B f g w U → (A g).val = U T := by
  choose v W hv using fun g : Signals c T => arc_exists h hν hT l hx hb f g
  let A (g : Signals c T) : Solenoidal Ω := ⟨W g T,(hv g).tangent_endpoint hT.le⟩
  have ha : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro g
    refine Metric.continuousAt_iff.mpr ?_
    intro ε hε
    refine (arc_stability h hT.le hν l x M ‖g‖ f c).elim ?_
    intro C hC
    refine ⟨ε/C,div_pos hε hC.1,?_⟩
    intro g' hg'
    have he := hC.2 B hb g' g le_rfl (v g') (v g) (W g') (W g)
      (hv g') (hv g) T ⟨hT.le,le_rfl⟩
    rw [dist_eq_norm] at hg' ⊢
    exact ((le_add_of_nonneg_right (norm_nonneg (v g'-v g))).trans he).trans_lt
      ((lt_div_iff₀' hC.1).mp hg')
  refine ⟨⟨A,ha⟩,?_⟩
  intro g w U a
  exact (arc_unique (hv g) a hν hb).1 (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩)

/-- Append a force-driven free interval, with no restrictions on its
positive length. The resulting endpoint is continuous in the H¹ norm. -/
theorem final_response (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hb : Bounded B M) (f : Lp (H Ω) 2 (time T)) (c : Arcs Ω Γ)
    (hσ : 0 < σ) (hF : MemLp F₀ 2 (time σ)) :
    ∃ A : C(Signals c T,X Ω), ∀ g w U, ArcPath h l ν x B f g w U →
      (∃ a : EnergyVelocity Ω ν σ (U T) F₀, val Ω (A g) = a.U σ) ∧
      ∀ a : EnergyVelocity Ω ν σ (U T) F₀, val Ω (A g) = a.U σ := by
  obtain ⟨E,hE⟩ := arc_response h hT hν l hx hb f c
  obtain ⟨R,hR⟩ := Planar.FreeControl.smoothing h hν hσ hF
  refine ⟨R.comp E,?_⟩
  intro g w U b
  rw [← hE g w U b]
  obtain ⟨a⟩ := h.exists_energy_velocity hσ hν (E g).val (E g).property _ hF
  exact ⟨⟨a,hR (E g) a⟩,hR (E g)⟩
end SingleControl.Cone.Rough
