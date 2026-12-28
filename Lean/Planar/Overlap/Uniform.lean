module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Kernel

/-! # A uniform estimate for each derivative of the averaged tensor -/
@[expose] public noncomputable section
namespace Planar.Overlap
open Filter Set MeasureTheory FlowAnalysis FlowAnalysis.Concentration
open scoped Topology NNReal
set_option maxHeartbeats 1500000

variable {s t : ℝ} {n : Plane} {φ : Plane → ℝ}

/-- The tensor Sₜ on p. 42. In this form the derivative always falls on φ. -/
def average (s : ℝ) (n : Plane) (t : ℝ) (φ : Plane → ℝ) (j : Entry) : Plane → ℝ :=
  testConvolution φ (kernel s n t j) volume

def target (n : Plane) (φ : Plane → ℝ) (j : Entry) (x : Plane) : ℝ :=
  φ x * projection n j

private theorem pointwise_error (hn : sq n = 1) (ht : 0 < t) (hts : t < s)
    {L : ℝ≥0} {C : ℝ} (hφ : LipschitzWith L φ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (j : Entry) (x p : Plane) :
    ‖φ (x-p) • kernel s n t j p - density s n t p * target n φ j x‖ ≤
      density s n t p * ((L : ℝ) * radius s t + C * ((s^2 - t^2) / t^2)) := by
  rw [kernel_formula hn ht hts,target,smul_eq_mul]
  by_cases hw : weight s n t p = 0
  · simp [density,hw]
  have hx : ‖φ (x-p) - φ x‖ ≤ (L : ℝ) * radius s t := by
    rw [← dist_eq_norm]
    refine (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    simpa only [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg] using
      weight_support hn s t p hw
  have hy : ‖projection p j / t^2‖ ≤ (s^2 - t^2) / t^2 := by
    rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact div_le_div_of_nonneg_right ((projection_le p j).trans (overlap hn hw).le)
      (sq_nonneg _)
  have hq : ‖projection n j‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (projection_le n j).trans_eq hn
  rw [show φ (x-p) * (density s n t p * (projection n j - projection p j / t^2)) -
      density s n t p * (φ x * projection n j) = density s n t p *
        ((φ (x-p)-φ x) * projection n j - φ (x-p) * (projection p j / t^2)) by ring,
    norm_mul,Real.norm_of_nonneg (density_nonneg hn ht hts p)]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg hn ht hts p)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hq).trans hx
  · rw [norm_mul]
    exact mul_le_mul (hC _) hy (norm_nonneg _) ((norm_nonneg _).trans (hC x))

/-- The two terms are the translation error and the quadratic remainder
of the mixed tensor, normalized by the actual scalar mass. -/
theorem average_error (hn : sq n = 1) (ht : 0 < t) (hts : t < s)
    {L : ℝ≥0} {C : ℝ} (hφ : LipschitzWith L φ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (j : Entry) (x : Plane) :
    ‖average s n t φ j x - target n φ j x‖ ≤
      (L : ℝ) * radius s t + C * ((s^2 - t^2) / t^2) := by
  let B := (L : ℝ) * radius s t + C * ((s^2 - t^2) / t^2)
  have hf := integrable_testConvolution hφ.continuous hC (kernel_integrable hn s t j) x
  have hd := density_integrable hn s t
  have he := norm_integral_le_of_norm_le (hd.mul_const B)
    (Eventually.of_forall (pointwise_error hn ht hts hφ hC j x))
  rw [integral_sub hf (hd.mul_const _),integral_mul_const,integral_mul_const,
    density_mass hn ht hts,one_mul,one_mul] at he
  exact he

theorem average_uniform (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ 1 φ) (j : Entry) :
    TendstoUniformly (fun t => average s n t φ j) (target n φ j) (𝓝[<] s) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by norm_num)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have h : Tendsto (fun t : ℝ => t^2) (𝓝[<] s) (𝓝 (s^2)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2
  have hk : Tendsto (fun t : ℝ => s^2 - t^2) (𝓝[<] s) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => s^2 - t^2) (𝓝[<] s) (𝓝 (s^2 - s^2)) :=
      (tendsto_const_nhds (x := s^2)).sub h
    rwa [sub_self] at hh
  have he : Tendsto (fun t => (L : ℝ) * radius s t + C * ((s^2 - t^2) / t^2))
      (𝓝[<] s) (𝓝 0) := by
    simpa only [radius,Pi.div_apply,Real.sqrt_zero,zero_div,mul_zero,add_zero] using
      (hk.sqrt.const_mul (L : ℝ)).add ((hk.div h (by positivity)).const_mul C)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hs,he.eventually_lt_const hε] with t ht hε' x
  rw [dist_comm,dist_eq_norm]
  exact (average_error hn ht.1 ht.2 hL hC j x).trans_lt hε'

theorem average_derivative (hn : sq n = 1) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s t : ℝ) (j : Entry) (vs : List Plane) :
    directionalWord vs (average s n t φ j) =
      average s n t (directionalWord vs φ) j :=
  directionalWord_testConvolution hc hφ (kernel_integrable hn s t j) vs

theorem derivative_uniform (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Entry) (vs : List Plane) :
    TendstoUniformly (fun t => directionalWord vs (average s n t φ j))
      (directionalWord vs (target n φ j)) (𝓝[<] s) := by
  have h : directionalWord vs (target n φ j) = target n (directionalWord vs φ) j :=
    directionalWord_smul_const hφ (projection n j) vs
  simp_rw [h,average_derivative hn hc hφ]
  exact average_uniform hn hs (hasCompactSupport_directionalWord hc vs)
    ((contDiff_directionalWord hφ vs).of_le (by simp)) j

end Planar.Overlap
