module
public import SingleControl.ImpulseDataWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The drift in the fixed finite-dimensional space -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.ImpulseGeneral
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff InnerProductSpace
variable {A E Γ Ω : Set Plane} {B J K T h γ δ t : ℝ}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
  {r : Raw dom Y V₀ T γ h B p l G P}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

def drift (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (Y₀ : E₀) (e : η → E₀) (w : η → κ × Fin m → ℝ) (t : ℝ) : E₀ :=
  weight c (meanPulse p σ h) t • Y₀ + ∑ j, weight c (w j) t • e j

def cap (m : ℕ) (B R : ℝ) (Y₀ : E₀) (e : η → E₀) :=
  (B + m * B^2) * ‖Y₀‖ + ∑ j, (m * R) * ‖e j‖

omit [NormedSpace ℝ E₀] in
theorem cap_nonneg (m : ℕ) {R : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ R)
    (Y₀ : E₀) (e : η → E₀) : 0 ≤ cap m B R Y₀ e :=
  add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _))

theorem drift_bound (r : Raw dom Y V₀ T γ h B p l G P) (c : Cells T h p)
    {w : η → κ × Fin m → ℝ} {R : ℝ} (hr : 0 ≤ R) (hw : ∀ j i, |w j i| ≤ R)
    (Y₀ : E₀) (e : η → E₀) (ht : t ∈ Icc 0 T) :
    ‖r.a t • Y₀ + drift c r.σ Y₀ e w t‖ ≤ cap m B R Y₀ e := by
  rw [drift,← add_assoc,← add_smul,cap]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
      (r.bg.amplitude t ht) (weight_bound c (sq_nonneg _) (pulse_weight r) t))) (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (weight_bound c hr (hw j) t) (norm_nonneg _)

end SingleControl.ImpulseData

