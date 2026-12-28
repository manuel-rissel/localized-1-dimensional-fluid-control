module
public import SingleControl.PulsePassageInverse

/-! # The induced linear contraction on scalar vorticities -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian
open scoped Topology InnerProductSpace

namespace PartialMotion
variable {A : Set Plane} {B h ρ : ℝ} (m : PartialMotion A B h ρ)
local notation "μ₀" => volume.restrict (interior A)
local notation "X₀" => Scalar (interior A)

def moved (z : X₀) : X₀ := (m.reverse.indicator_mem (Lp.memLp z)).toLp _

private theorem moved_ae (z : X₀) {u : Plane → ℝ} (hu : ⇑z =ᵐ[μ₀] u) :
    ⇑(m.moved z) =ᵐ[μ₀] m.D.indicator (u ∘ m.inverse) := by
  refine (m.reverse.indicator_mem (Lp.memLp z)).coeFn_toLp.trans ?_
  have he := m.inverse_area.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset m.step.survivors hu)
  rw [← Measure.restrict_restrict_of_subset (μ := volume) m.reverse.survivors] at he
  filter_upwards [(ae_restrict_iff' m.measurable).mp he] with x hx
  by_cases h : x ∈ m.D
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact hx h
  rw [indicator_of_notMem h,indicator_of_notMem h]

theorem moves_aux (z : X₀) : Motion.Moves m.S m.D m.F z (m.moved z) := by
  have he := m.moved_ae z EventuallyEq.rfl
  constructor
  · have ht := m.step.area.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset m.step.target he)
    filter_upwards [ht,ae_restrict_mem m.step.measurable] with x hx hs
    rw [hx,indicator_of_mem (m.targets hs),Function.comp_apply,m.left hs]
  · filter_upwards [he] with y hy hd
    rw [hy,indicator_of_notMem hd]

def linear : X₀ →ₗ[ℝ] X₀ where
  toFun := m.moved
  map_add' u v := by
    apply Lp.ext
    refine (m.moved_ae _ (Lp.coeFn_add u v)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [m.moved_ae u EventuallyEq.rfl,m.moved_ae v EventuallyEq.rfl] with y hu hv
    rw [Pi.add_apply,hu,hv]
    by_cases hy : y ∈ m.D <;> simp [hy]
  map_smul' r u := by
    apply Lp.ext
    refine (m.moved_ae _ (Lp.coeFn_smul r u)).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [m.moved_ae u EventuallyEq.rfl] with y hu
    rw [Pi.smul_apply,hu]
    by_cases hy : y ∈ m.D <;> simp [hy]

/-- Pull back along the inverse on the image, with value zero everywhere else. -/
def operator : X₀ →L[ℝ] X₀ :=
  m.linear.mkContinuous 1 fun z => (m.step.contraction (m.moves_aux z)).trans_eq (one_mul _).symm

theorem operator_ae {z : X₀} {u : Plane → ℝ} (hu : ⇑z =ᵐ[μ₀] u) :
    ⇑(m.operator z) =ᵐ[μ₀] m.D.indicator (u ∘ m.inverse) :=
  m.moved_ae z hu

theorem moves (z : X₀) : Motion.Moves m.S m.D m.F z (m.operator z) := m.moves_aux z

theorem contraction (z : X₀) : ‖m.operator z‖ ≤ ‖z‖ := m.step.contraction (m.moves z)

theorem op_norm : ‖m.operator‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
    (m.contraction z).trans_eq (one_mul _).symm

end PartialMotion
end SingleControl.ImpulseGeneral
