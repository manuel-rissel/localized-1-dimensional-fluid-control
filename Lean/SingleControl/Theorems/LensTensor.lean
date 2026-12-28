module
public import SingleControl.Theorems.LensDensity

/-! # Frobenius norm of the mixed tensor at each displacement -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

theorem multiplicity_pos (j : Entry) : 0 < multiplicity j := by
  cases j <;> norm_num [Planar.Overlap.multiplicity]

theorem projection_sq (p : Plane) :
    (∑ j : Entry, multiplicity j * (projection p j)^2) = (Planar.Overlap.sq p)^2 := by
  rw [show (Finset.univ : Finset Entry) = {.nn,.ee,.ne} from rfl]
  simp [Planar.Overlap.multiplicity,projection,Planar.Overlap.sq]
  ring

theorem split_scalar (a b A B : ℝ) :
    A*B*(a-b)^2 ≤ (A+B)*(B*a^2+A*b^2) := by
  nlinarith only [sq_nonneg (B*a+A*b)]

/-- Free weights give the exact triangle inequality after summation.
The off-diagonal entry occurs twice in the Frobenius norm. -/
theorem split_tensor (hn : Planar.Overlap.sq n = 1) (A B : ℝ)
    (a b t : ℝ) (p : Plane) :
    A * B * (∑ j : Entry, multiplicity j *
      (a * projection n j - b * (projection p j / t^2))^2) ≤
      (A+B) * (B*a^2 + A*(Planar.Overlap.sq p/t^2)^2*b^2) := by
  calc
    _ ≤ (A+B) * ((B*a^2) * ∑ j : Entry, multiplicity j * (projection n j)^2 +
        (A*(b/t^2)^2) * ∑ j : Entry, multiplicity j * (projection p j)^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_left
        (split_scalar (a * projection n j) (b * (projection p j / t^2)) A B)
        (multiplicity_pos j).le
      convert h using 1 <;> ring
    _ = _ := by
      rw [projection_sq,projection_sq,hn]
      ring

theorem radius_sq (ht : 0 < t) (hts : t < s) : radius s t ^ 2 = s^2 - t^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hts.le 2))

theorem in_lens (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    {p : Plane} (hp : density s n t p ≠ 0) : Planar.Overlap.sq p ≤ radius s t ^ 2 := by
  rw [radius_sq ht hts]
  exact (overlap hn (fun h => hp (by simp [density,h]))).le

theorem weighted_tensor (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (φ : Plane → ℝ) (x p : Plane) :
    A*B * (∑ j : Entry, multiplicity j * (density s n t p * (term n t φ x j p)^2)) ≤
      (A+B) * (B * (density s n t p * (φ (x-p)-φ x)^2) +
        A*(radius s t^2/t^2)^2 * (density s n t p * φ (x-p)^2)) := by
  by_cases hp : density s n t p = 0
  · simp [hp]
  have hv : 0 ≤ Planar.Overlap.sq p := by unfold Planar.Overlap.sq; positivity
  have h := in_lens hn ht hts hp
  have hle := density_nonneg hn ht hts p
  have hh := split_tensor hn A B (φ (x-p)-φ x) (φ (x-p)) t p
  calc
    _ = density s n t p * (A*B *
        ∑ j : Entry, multiplicity j * (term n t φ x j p)^2) := by
      rw [mul_left_comm (density s n t p), Finset.mul_sum (a := density s n t p)]
      simp only [mul_left_comm (density s n t p)]
    _ ≤ density s n t p * ((A+B) * (B*(φ (x-p)-φ x)^2 +
        A*(Planar.Overlap.sq p/t^2)^2*φ (x-p)^2)) := mul_le_mul_of_nonneg_left hh hle
    _ ≤ density s n t p * ((A+B) * (B*(φ (x-p)-φ x)^2 +
        A*(radius s t^2/t^2)^2*φ (x-p)^2)) := by gcongr
    _ = _ := by ring

end SingleControl.Theorems.Lens
