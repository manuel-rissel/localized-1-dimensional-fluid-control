module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Bounded

/-! # Open, dense, full-measure family of coefficients in Remark 5.4 -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

/-- The admissible set of coefficients of the three steady fields. -/
def coefficients : Set (Fin 3 → ℝ) := {s | s 0 * s 1 * s 2 ≠ 0}

/-- The last assertion of Remark 5.4, common to both domains. -/
theorem generic_coefficients :
    IsOpen coefficients ∧ Dense coefficients ∧ (∀ᵐ s ∂volume, s ∈ coefficients) := by
  have he (i : Fin 3) : ∀ᵐ s : Fin 3 → ℝ ∂volume, s i ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not,volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i 0
  have hf : ∀ᵐ s ∂volume, s ∈ coefficients := by
    filter_upwards [he 0,he 1,he 2] with s h₀ h₁ h₂
    exact mul_ne_zero (mul_ne_zero h₀ h₁) h₂
  exact ⟨isOpen_ne_fun (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2))
    continuous_const,Measure.dense_of_ae hf,hf⟩

end Planar.Interior.TwoDisk
