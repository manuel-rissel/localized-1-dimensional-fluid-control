module
public import SingleControl.Theorems.LensNorm

/-! # Exact quantitative H² estimate in the overlap calculation -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

theorem optimize {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ A B : ℝ, 0 < A → 0 < B → A*B*z^2 ≤ (A+B)*(B*x^2 + A*y^2)) :
    z ≤ x + y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let A := x + ε/2
  let B := y + ε/2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have ha : x ≤ A := le_add_of_nonneg_right (by positivity)
  have hb : y ≤ B := le_add_of_nonneg_right (by positivity)
  have hs : A*B*z^2 ≤ A*B*(A+B)^2 := calc
    _ ≤ (A+B)*(B*x^2 + A*y^2) := h A B hA hB
    _ ≤ (A+B)*(B*A^2 + A*B^2) := by gcongr
    _ = _ := by ring
  have hp := (mul_le_mul_iff_right₀ (mul_pos hA hB)).mp hs
  rw [show x+y+ε = A+B by unfold A B; ring]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hp

theorem squared_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * B * h2Distance (average s n t φ) (target n φ)^2 ≤
      (A+B) * (B * (radius s t * h2Gradient φ)^2 +
        A * (radius s t^2/t^2 * h2Norm φ)^2) := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset JetIndex)) (fun i _ =>
    scalar_bound hn ht hts (contDiff_directionalWord hφ (directions i))
      (hasCompactSupport_directionalWord hc _) hA hB)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [h2Distance_sq,mul_pow,mul_pow,h2Gradient_sq hφ hc,h2Norm_sq]
  simp only [jet_error hn hφ hc]
  exact hh.trans_eq (by ring)

theorem average_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    h2Distance (average s n t φ) (target n φ) ≤
      radius s t * h2Gradient φ + radius s t^2/t^2 * h2Norm φ := by
  apply optimize
  · unfold radius h2Gradient
    positivity
  · unfold h2Norm
    positivity
  exact fun _ _ hA hB => squared_bound hn ht hts hφ hc hA.le hB.le

/-- The physical mixed tensor is integrated in the midpoint variable.
The normalization is made only after convolution, with its exact mass. -/
theorem convolution_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    h2Distance (fun j x => -(∫ y, φ y * mixed s n t j (x-y)) / (2*t^2*mass s n t))
      (fun j x => φ x * projection n j) ≤
      radius s t * h2Gradient φ + radius s t^2/t^2 * h2Norm φ := by
  have hh := average_bound hn ht hts hφ hc
  have he : Planar.Overlap.average s n t φ =
      fun j x => -(∫ y, φ y * mixed s n t j (x-y)) / (2*t^2*mass s n t) :=
    funext fun j => funext (average_eq_integral s n t φ j)
  rw [he] at hh
  exact hh

theorem rate_limit (hs : 0 < s) (φ : Plane → ℝ) :
    Tendsto (fun t => radius s t * h2Gradient φ + radius s t^2/t^2 * h2Norm φ)
      (𝓝[<] s) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[<] s) (𝓝 (s^2)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2
  have hr : Tendsto (radius s) (𝓝[<] s) (𝓝 0) := by
    have h : Tendsto (fun t => s^2-t^2) (𝓝[<] s) (𝓝 (s^2-s^2)) :=
      (tendsto_const_nhds (x := s^2)).sub ht
    rw [sub_self] at h
    unfold radius
    simpa only [Real.sqrt_zero] using h.sqrt
  simpa only [Pi.div_apply,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_div,zero_mul,add_zero] using
    (hr.mul_const (h2Gradient φ)).add (((hr.pow 2).div ht (by positivity)).mul_const (h2Norm φ))

theorem convolution_limit (hn : Planar.Overlap.sq n = 1) (hs : 0 < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t =>
      h2Distance (fun j x => -(∫ y, φ y * mixed s n t j (x-y)) / (2*t^2*mass s n t))
        (fun j x => φ x * projection n j)) (𝓝[<] s) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ (rate_limit hs φ)
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  exact convolution_bound hn ht.1 ht.2 hφ hc

end SingleControl.Theorems.Lens
