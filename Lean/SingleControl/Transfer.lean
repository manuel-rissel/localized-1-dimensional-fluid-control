module
public import SingleControl.GridLimit
public import Boundary.Density
public import Boundary.Averaging
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The operator of a coupling on vorticities -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter LocalizedBoundary
open scoped Topology InnerProductSpace

variable {Ω : Set (ℝ × ℝ)} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {r s : Y → ℝ × ℝ}
local notation "μ" => volume.restrict Ω

def pull (hr : MeasurePreserving r ν μ) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ r hr).toContinuousLinearMap

/-- The source marginal is read by r and the target marginal by s. -/
def transfer (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ) :
    Vorticity Ω →L[ℝ] Vorticity Ω :=
  (ContinuousLinearMap.adjoint (pull hs)).comp (pull hr)

theorem transfer_norm (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ) :
    ‖transfer hr hs‖ ≤ 1 := by
  unfold transfer
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  apply (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
    (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one).trans
  exact le_of_eq (one_mul _)

theorem pairing (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ)
    {u v : Vorticity Ω} {h g : ℝ × ℝ → ℝ} (hh : Represents u h) (hg : Represents v g) :
    ⟪v,transfer hr hs u⟫_ℝ = ∫ y, h (r y) * g (s y) ∂ν := by
  rw [transfer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  have eu : (pull hr u : Y → ℝ) =ᵐ[ν] h ∘ r :=
    (Lp.coeFn_compMeasurePreserving u hr).trans
      (hr.quasiMeasurePreserving.ae_eq_comp hh.2.2.2.symm)
  have ev : (pull hs v : Y → ℝ) =ᵐ[ν] g ∘ s :=
    (Lp.coeFn_compMeasurePreserving v hs).trans
      (hs.quasiMeasurePreserving.ae_eq_comp hg.2.2.2.symm)
  apply integral_congr_ae
  filter_upwards [eu,ev] with y hu hv
  rw [Real.inner_apply,hu,hv,mul_comm]
  rfl

theorem trial_of_rep {u : Vorticity Ω} {h : ℝ × ℝ → ℝ} (hh : Represents u h) :
    ∃ C : ℝ, ∀ M : ℝ, C ≤ M → Trial h M := by
  obtain ⟨C,hC⟩ := hh.2.1.exists_bound_of_continuous hh.1.continuous
  refine ⟨C,fun M hM => ⟨hh.1.continuous.measurable,?_,
    hh.2.1.uniformContinuous_of_continuous hh.1.continuous⟩⟩
  intro x
  rw [← Real.norm_eq_abs]
  exact (hC x).trans hM

end SingleControl.Grid
