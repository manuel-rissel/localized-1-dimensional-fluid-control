module

public import Planar.AngularExample.Flux

/-! # Vanishing of the linearized moment -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

open WallEvolution
local notation "μ" => volume.restrict Ω
variable {o : Plane} {R c r : ℝ} {p : Four}

/-- Pairing of a scalar with the polynomial over the bounded domain. -/
def test (dom : Domain Ω Γ) (p : Four) : Scalar Ω →L[ℝ] ℝ :=
  innerSL ℝ (p.scalar dom)

theorem test_eq (dom : Domain Ω Γ) (p : Four) (f : Scalar Ω) :
    test dom p f = ∫ x in Ω, p.eval x * f x := by
  change ⟪p.scalar dom,f⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.coe_scalar dom] with x hx
  simp [hx,mul_comm]

/-- For every smooth input, not just those with zero moments, the
boundary contribution vanishes if the weight is constant there. -/
theorem test_self (hc : ∀ x ∈ frontier Ω, p.eval x = c) (hv : V ∈ valid dom) :
    test dom p (V.2.2.1 V.1) = 0 := by
  obtain ⟨G,hG⟩ := wallGeometry_flux dom
  obtain ⟨q,rfl⟩ := hv
  let g := representative Ω q
  have hg := representative_represents q
  obtain ⟨f,hf,hz,hl,he⟩ := dom.smooth_stream hg.1 hg.2.2.2.symm
  have hu : Velocity dom (pack dom q) (Extension.field f) := by
    filter_upwards [he] with x hx
    rw [Function.comp_apply] at hx
    rw [SmoothTrace.field_eq]
    exact congrArg vectorEquiv.symm hx
  have ha := advection_ae (pack_valid dom q) hg.1 hg.2.2.1 hg.2.2.2.symm hu
  apply (mul_eq_zero.mp (show 2 * test dom p ((pack dom q).2.2.1 (pack dom q).1) = 0 from ?_)).resolve_left two_ne_zero
  rw [test_eq,← integral_const_mul]
  refine Eq.trans ?_ ((hG _ (flux_smooth hf hg.1 p)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,ha] with x hx h
    rw [flux_div hf hg.1 _ _ (hl x hx),h]
  · simp_rw [flux_area G hf hz hc]
    exact integral_zero _ _

theorem test_linearized (hc : ∀ x ∈ frontier Ω, p.eval x = c)
    (hv : V ∈ valid dom) (hw : W ∈ valid dom) :
    test dom p (linearized V W) = 0 := by
  have ha := test_self hc ((valid dom).add_mem hv hw)
  simp only [Prod.fst_add,Prod.snd_add,add_apply,map_add,
    test_self hc hv,test_self hc hw,zero_add,add_zero] at ha
  rwa [linearized,map_add,add_comm]

end Planar.Interior.AngularExample
