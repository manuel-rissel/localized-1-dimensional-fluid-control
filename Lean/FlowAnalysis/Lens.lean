module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Geometry of two nearly tangent vortex supports

The disk inequalities hold on the closed supports. They give bounds
on the dimensions of the overlap and on the normalization of the kernel.
-/

namespace FlowAnalysis
namespace Lens

/-- Closed overlap of disks of radius `R` centered at `±(2R-η)/2`. -/
def InLens (R η ξ ζ : ℝ) : Prop :=
  (ξ + (2 * R - η) / 2) ^ 2 + ζ ^ 2 ≤ R ^ 2 ∧
  (ξ - (2 * R - η) / 2) ^ 2 + ζ ^ 2 ≤ R ^ 2

theorem longitudinal_bound {R η ξ ζ : ℝ} (hR : 0 < R)
    (h : InLens R η ξ ζ) : |ξ| ≤ η / 2 := by
  obtain ⟨hp, hm⟩ := h
  have hpu : ξ + (2 * R - η) / 2 ≤ R :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ζ]) hR.le
  have hml : -R ≤ ξ - (2 * R - η) / 2 :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ζ]) hR.le).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Averaging the two disk inequalities gives an even sharper radial bound
than the factor-two support radius used. -/
theorem radial_bound {R η ξ ζ : ℝ} (h : InLens R η ξ ζ) :
    ξ ^ 2 + ζ ^ 2 ≤ R * η := by
  obtain ⟨hp, hm⟩ := h
  nlinarith [sq_nonneg η]

theorem transverse_bound {R η ξ ζ : ℝ} (h : InLens R η ξ ζ) :
    ζ ^ 2 ≤ R * η := by
  have := radial_bound h
  nlinarith [sq_nonneg ξ]

theorem gap_bound {R η ξ ζ : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (h : InLens R η ξ ζ) :
    (3 / 4 : ℝ) * R ^ 2 ≤ (2 * R - η) ^ 2 / 4 - ξ ^ 2 := by
  have hξ := longitudinal_bound hR h
  have hξsq : ξ ^ 2 ≤ (η / 2) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg ξ) (show 0 ≤ η / 2 by positivity)).mpr hξ
  have hmul : R * η ≤ R * (R / 4) := mul_le_mul_of_nonneg_left hηR hR.le
  nlinarith

/-- The three geometric bounds on the overlap. -/
theorem bounds {R η ξ ζ : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (h : InLens R η ξ ζ) :
    |ξ| ≤ η / 2 ∧ ζ ^ 2 ≤ R * η ∧
      (3 / 4 : ℝ) * R ^ 2 ≤ (2 * R - η) ^ 2 / 4 - ξ ^ 2 :=
  ⟨longitudinal_bound hR h, transverse_bound h, gap_bound hR hη hηR h⟩

theorem support_radius {R η ξ ζ : ℝ} (h : InLens R η ξ ζ) :
    Real.sqrt (ξ ^ 2 + ζ ^ 2) ≤ 2 * Real.sqrt (R * η) := by
  have hr := Real.sqrt_le_sqrt (radial_bound h)
  nlinarith [Real.sqrt_nonneg (R * η)]

/-- The overlap has an interior point: the origin satisfies both disk
inequalities strictly when `0 < η < R/4`.  Positivity of the weighted integral
uses the bump's positivity and measure-theoretic arguments. -/
theorem center_strictly_inside {R η : ℝ}
    (hη : 0 < η) (hηR : η < R / 4) :
    ((2 * R - η) / 2) ^ 2 < R ^ 2 := by
  have hx : 0 < η * (R - η / 4) := mul_pos hη (by linarith)
  nlinarith

/-- Positive integrated weight and the gap estimate imply a positive
normalizing mass. Here `a` and `m` stand for the actual integrals, but their
integral lower bound remains an explicit premise. -/
theorem normalization_positive {R a m : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hm : (3 / 2 : ℝ) * R ^ 2 * a ≤ m) : 0 < m := by
  have : 0 < (3 / 2 : ℝ) * R ^ 2 * a := by positivity
  linarith

/-- Numerical deduction of the normalized `nn` total-variation estimate.
The hypotheses explicitly expose which integral estimates are not formalized
in this module. -/
theorem normalized_nn_bound {R η a m N : ℝ} (hR : 0 < R)
    (hη : 0 ≤ η) (hm : 0 < m)
    (hlower : (3 / 2 : ℝ) * R ^ 2 * a ≤ m)
    (hupper : N ≤ 2 * R * η * a) :
    N / m ≤ 4 * η / (3 * R) := by
  apply (div_le_iff₀ hm).mpr
  calc
    N ≤ 2 * R * η * a := hupper
    _ = (4 * η / (3 * R)) * ((3 / 2 : ℝ) * R ^ 2 * a) := by
      field_simp
      ring
    _ ≤ (4 * η / (3 * R)) * m :=
      mul_le_mul_of_nonneg_left hlower (by positivity)

end Lens
end FlowAnalysis
