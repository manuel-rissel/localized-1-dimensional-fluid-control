module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Layers.Separation

/-! # A single Gaussian constant for all radii and diffusion scales -/

@[expose] public noncomputable section
namespace Planar.Comparison
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {A B C L M R S T δ κ ν r q η a b : ℝ}
  {z : Scalar Ω} {e : ℝ → ℝ} {V : ℝ → Plane → Vec} {D : Drift Ω}
  {u : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
open Metric

open Layers

/-- Gaussian decay exponent in the wall comparison. -/
def penalty (C r E κ : ℝ) := (max (r-C*(E+κ)) 0)^2 / (C*κ)

theorem scale_bound {H : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hr : 0 < r) (hT : T ≤ S) :
    r ≤ (H / shrink L S) * (shrink L T * (r/H)) := by
  have h : shrink L S ≤ shrink L T := by
    unfold shrink
    gcongr
  calc
    r = (H / shrink L S) * (shrink L S * (r/H)) := by
      field_simp [(shrink_pos L S).ne']
    _ ≤ _ := by have := shrink_pos L S; gcongr

/-- Either the exponent is small enough that the uniform bound
suffices, or the moving-ball comparison applies with that exponent. -/
theorem scales {E : ℝ} (ha : 0 < A) (hr : 0 < r) (hE : 0 ≤ E) (hk : 0 < κ)
    (hb : r ≤ A * R) (h₁ : A ≤ C) (h₂ : 4*A^2 ≤ C) :
    penalty C r E κ ≤ 1 ∨
      E ≤ R ∧ 2*κ ≤ R^2 ∧ penalty C r E κ * κ ≤ (3/4)*R^2 := by
  have hC := ha.trans_le h₁
  have hm : max (r-C*(E+κ)) 0 ≤ r :=
    max_le (sub_le_self _ (by positivity)) hr.le
  have hx := (pow_le_pow_left₀ (le_max_right _ 0) (hm.trans hb) 2)
  rw [mul_pow] at hx
  have hi : penalty C r E κ * κ ≤ (1/4)*R^2 := by
    unfold penalty
    rw [← div_div,div_mul_cancel₀ _ hk.ne']
    apply (div_le_iff₀ hC).mpr
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg R)]
  by_cases he : E ≤ R
  · by_cases hs : 2*κ ≤ R^2
    · exact Or.inr ⟨he,hs,by linarith [sq_nonneg R]⟩
    left
    exact le_of_mul_le_mul_right (by linarith) hk
  have hu : r ≤ C*(E+κ) := hb.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge he) ha.le).trans
    (mul_le_mul h₁ (le_add_of_nonneg_right hk.le) hE hC.le))
  left
  simp [penalty,max_eq_right (sub_nonpos.mpr hu)]

theorem small_penalty {d : ℝ} (h : d ≤ 1) (hM : 0 ≤ M) :
    M ≤ 4*M*Real.exp (-d) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm M]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h).trans
    (by linarith [Real.exp_one_lt_d9])) hM

end Planar.Comparison
