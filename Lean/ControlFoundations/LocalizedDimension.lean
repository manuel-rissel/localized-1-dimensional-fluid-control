module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationDimension
public import FlowAnalysis.PhysicalTranslatedControl
public import FlowAnalysis.PeriodControlFamilies

/-!
# Dimension under translation and change of period

Both changes of variables are linear equivalences of the physical
velocity fields. In particular they preserve the dimension of the span
before any projection or passage to Sobolev equivalence classes.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Localized

open FlowAnalysis RealSmoothSobolev PhysicalActuatorCoefficients

theorem translate_dimension (z : ℝ × ℝ) {N : ℕ} (g : Fin N → SmoothField) :
    Module.finrank ℝ (physicalSpan (fun i => PhysicalTranslation.translate z (g i))) =
      Module.finrank ℝ (physicalSpan g) := by
  let e : SmoothField ≃ₗ[ℝ] SmoothField :=
    { PhysicalTranslation.translate z with
      invFun := PhysicalTranslation.translate (-z)
      left_inv := PhysicalTranslation.translate_neg z
      right_inv := PhysicalTranslation.translate_neg_right z }
  unfold physicalSpan
  rw [← PhysicalTranslatedControl.space_span]
  exact e.finrank_map_eq _

theorem rescale_dimension {L : ℝ} (hL : 0 < L) {N : ℕ} (g : Fin N → SmoothField) :
    Module.finrank ℝ (PeriodControlFamilies.physicalSpan
      (fun i => PeriodGeometry.rescale hL (g i))) =
      Module.finrank ℝ (physicalSpan g) := by
  unfold PeriodControlFamilies.physicalSpan
  rw [← PeriodControl.space_span]
  exact (PeriodGeometry.rescale hL).finrank_map_eq _

theorem pair_dimension (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (hasmall : a < 1/10) :
    Module.finrank ℝ (physicalSpan (fun i => PhysicalTranslation.translate z
      (Profiles.profile ha i))) = 2 :=
  (translate_dimension z (Profiles.profile ha)).trans (RotationDimension.dimension ha hasmall)

/-- The two physical fields on the period-L torus are linearly independent. -/
theorem periodic_pair_dimension {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) {a : ℝ}
    (ha : 0 < a) (hasmall : a < 1/10) :
    Module.finrank ℝ (PeriodControlFamilies.physicalSpan
      (fun i => PeriodGeometry.rescale hL
        (PhysicalTranslation.translate z (Profiles.profile ha i)))) = 2 :=
  (rescale_dimension hL (fun i => PhysicalTranslation.translate z
    (Profiles.profile ha i))).trans (pair_dimension z ha hasmall)

end ControlFoundations.Localized
