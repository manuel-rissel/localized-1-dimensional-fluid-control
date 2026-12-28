module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Tactic

@[expose] public section

/-! # The elementary absorption inequality used in viscous uniqueness -/

namespace FlowAnalysis.DissipativeYoung

/-- A squared trilinear estimate is absorbed into a positive viscous
gradient term. The resulting energy coefficient is affine in `B`. -/
theorem abs_le {q B E D ν : ℝ} (hν : 0 < ν) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hq : q ^ 2 ≤ B * E * (E + D)) :
    |q| ≤ ν * D + (B / ν + ν) * E := by
  let A : ℝ := B / ν + ν
  have hAn : 0 ≤ A := by dsimp [A]; positivity
  have hνA : ν * A = B + ν ^ 2 := by
    dsimp [A]
    field_simp
  have hνleA : ν ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_left (div_nonneg hB hν.le)
  have hAsq : B ≤ A ^ 2 := by
    nlinarith only [hνA, mul_nonneg hAn (sub_nonneg.mpr hνleA), sq_nonneg ν]
  have hcross : B ≤ 2 * ν * A := by nlinarith only [hνA, hB, sq_nonneg ν]
  have hR : 0 ≤ ν * D + A * E := add_nonneg (mul_nonneg hν.le hD) (mul_nonneg hAn hE)
  have hR2 : q ^ 2 ≤ (ν * D + A * E) ^ 2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hAsq) (sq_nonneg E)
    have h2 := mul_nonneg (sub_nonneg.mpr hcross) (mul_nonneg hE hD)
    nlinarith only [hq, h1, h2, sq_nonneg (ν * D)]
  have habs : |q| ^ 2 ≤ (ν * D + A * E) ^ 2 := by rwa [sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp habs

end FlowAnalysis.DissipativeYoung
