module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.InteriorEstimate

/-! # A bounded forcing operator in every spatial derivative norm -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

theorem interior_weight (dom : Domain Ω Γ) (hc : IsCompact A) (hi : A ⊆ Ω) :
    ∃ ρ : Plane → ℝ, Weight ρ ∧ ∀ x ∈ A, Inside Ω ρ x := by
  let H (p : (Plane × ℝ) × Plane) := p.1.1 + p.1.2 • p.2
  have hh : Continuous H := continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd)
  have hi' : (A ×ˢ Icc (0:ℝ) 1) ×ˢ ({0} : Set Plane) ⊆ H ⁻¹' Ω := by
    rintro ⟨⟨x,t⟩,z⟩ ⟨⟨hx,_⟩,hz⟩
    change z = 0 at hz
    simpa [H,hz] using hi hx
  obtain ⟨_,V,_,ho,hx,hz,he⟩ := generalized_tube_lemma
    (hc.prod isCompact_Icc) isCompact_singleton (dom.isOpen.preimage hh) hi'
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hz (mem_singleton _)))
  obtain ⟨ρ,hρ,hr'⟩ := weight_exists hr
  exact ⟨ρ,hρ,fun x h t ht z h' => he (show ((x,t),z) ∈ _ ×ˢ V from
    ⟨hx ⟨h,ht⟩,hs (hr' h')⟩)⟩

/-- Jointly smooth functions, with no support restrictions away from the time interval. -/
structure Packet where
  f : ℝ → Plane → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry f)

theorem Packet.slice (P : Packet) (t : ℝ) : ContDiff ℝ ∞ (P.f t) := smooth_slice P.smooth t

def Packet.atTime (P : Packet) (dom : Domain Ω Γ) (t : ℝ) : Scalar Ω :=
  value dom (P.slice t).continuous

/-- The nonlocal forcing in the linearised vorticity equation. -/
def source (dom : Domain Ω Γ) (h : Weight ρ) (G P : Packet) : Packet where
  f t x := -(fderiv ℝ (G.f t) x (inverse dom h (P.slice t).continuous x))
  smooth := ((smooth_dx G.smooth).clm_apply (smooth_inverse dom h P.smooth)).neg

theorem source_support (dom : Domain Ω Γ) (h : Weight ρ) (G P : Packet) (t : ℝ) :
    tsupport ((source dom h G P).f t) ⊆ tsupport (G.f t) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h'
  exact hx (by simp [source,fderiv_of_notMem_tsupport ℝ h'])

theorem source_eq (dom : Domain Ω Γ) (h : Weight ρ) (G P : Packet)
    (hw : W ∈ valid dom) (he : ⇑W.1 =ᵐ[μΩ] G.f t) (ht : tsupport (G.f t) ⊆ Ω)
    (hi : ∀ x ∈ tsupport (G.f t), Inside Ω ρ x) :
    (source dom h G P).atTime dom t = -(W.2.2.1 (P.atTime dom t)) := by
  obtain ⟨u,hu,hv⟩ := inverse_velocity dom h (P.slice t)
  let Q : Data Ω := (P.atTime dom t,0,0,0)
  have had := WallEvolution.advection_ae (V := Q) hw (G.slice t) ht he hu
  apply Lp.ext
  refine (value_ae dom ((source dom h G P).slice t).continuous).trans ?_
  filter_upwards [had,Lp.coeFn_neg (W.2.2.1 Q.1)] with x ha hn
  change _ = (-(W.2.2.1 Q.1)) x
  rw [hn,Pi.neg_apply,ha]
  by_cases hx : x ∈ tsupport (G.f t)
  · exact congrArg (fun v => -(fderiv ℝ (G.f t) x v)) (hv x (hi x hx))
  · simp [source,fderiv_of_notMem_tsupport ℝ hx]

theorem source_estimate (dom : Domain Ω Γ) (h : Weight ρ) (G : Packet)
    (hA : IsCompact A) (hs : ∀ t ∈ Icc 0 S, tsupport (G.f t) ⊆ A) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Packet) (t : ℝ), t ∈ Icc 0 S → ∀ {a : ℝ},
      (∀ x, Through n (P.f t) x a) → ∀ x, Through n ((source dom h G P).f t) x (C*a) := by
  obtain ⟨B,hB,hb⟩ := inverse_estimate dom h hA n
  have hh : ContDiff ℝ ∞ (fun p : Plane × ℝ => fderiv ℝ (G.f p.2) p.1) :=
    (smooth_dx G.smooth).comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨M,hM,hm⟩ := section_uniform hh hA (isCompact_Icc (a := (0:ℝ)) (b := S)) n
  have hM' := zero_le_one.trans hM
  refine ⟨2^n*M*B,by positivity,?_⟩
  intro P t ht a ha x
  by_cases hx : x ∈ A
  · have hh' := Through.apply ((G.slice t).fderiv_right (by simp))
      (inverse_smooth dom h (P.slice t)) (hm x hx t ht) (hb (P.slice t) ha x hx)
    intro j hj
    change ‖iteratedFDeriv ℝ j (-(fun y => fderiv ℝ (G.f t) y
      (inverse dom h (P.slice t).continuous y))) x‖ ≤ _
    rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg,mul_assoc (2^n*M)]
    exact hh' j hj
  · have := (ha x).nonneg
    exact Through.off (fun hx' => hx (hs t ht (source_support dom h G P t hx'))) (by positivity)

end Planar.Interior.SmoothReturn
