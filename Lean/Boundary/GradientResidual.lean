module
public import Boundary.Layers

/-!
# Residual control by gradient dissipation

For an error estimated by the spatial gradient, the time integral of
the squared norm costs one inverse power of the compression parameter.
Young's inequality leaves a factor of its square root in the integrated
residual.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Filter
open scoped Topology

/-- Square-integrable dissipation gives an explicit bound in fast time. -/
theorem integrated_gradient {a : ℝ → ℝ} {δ S B : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (hi : IntervalIntegrable a volume 0 S)
    (hj : IntervalIntegrable (fun s => a s ^ 2) volume 0 S)
    (hB : δ * (∫ s in (0 : ℝ)..S, a s ^ 2) ≤ B) :
    (∫ s in (0 : ℝ)..S, δ * (1 + a s)) ≤ Real.sqrt δ * (2*S + B) := by
  let q := Real.sqrt δ
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hq2 : q ^ 2 = δ := Real.sq_sqrt hδ
  have hcmp (s : ℝ) : δ * (1 + a s) ≤ q * (2 + δ * (a s)^2) := by
    have hy : q * a s ≤ 1 + (q * a s)^2 := by
      linarith only [sq_nonneg (q * a s - 1/2)]
    rw [mul_pow, hq2] at hy
    calc
      _ = q * (q + q * a s) := by rw [← hq2]; ring
      _ ≤ q * (2 + δ * (a s)^2) := mul_le_mul_of_nonneg_left (by linarith only [hq1, hy]) hq
  have hm : (∫ s in (0 : ℝ)..S, δ * (1 + a s)) ≤
      ∫ s in (0 : ℝ)..S, q * (2 + δ * a s ^ 2) :=
    intervalIntegral.integral_mono hS ((intervalIntegrable_const.add hi).const_mul δ)
      ((intervalIntegrable_const.add (hj.const_mul δ)).const_mul q) hcmp
  rw [intervalIntegral.integral_const_mul q,
    intervalIntegral.integral_add (intervalIntegrable_const (c := (2 : ℝ))) (hj.const_mul δ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul δ (fun x => a x ^ 2), mul_comm S] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) hq)

/-- The integrated remainder tends to zero under the gradient estimate
and exponential decay outside the layer. -/
theorem gradient_residual_limit {a g : ℝ → ℝ → ℝ} {S C B c M : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hc : 0 < c)
    (hg : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (g δ) volume 0 S ∧
       0 ≤ᵐ[volume.restrict (Icc 0 S)] g δ)
    (ha : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (a δ) volume 0 S ∧
       IntervalIntegrable (fun s => a δ s ^ 2) volume 0 S ∧
       δ * (∫ s in (0:ℝ)..S, a δ s ^ 2) ≤ B)
    (hu : ∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume.restrict (Icc 0 S),
       g δ s ≤ C * (δ * (1 + a δ s)) + M * Real.exp (-c / Real.sqrt δ)) :
    Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hx : Tendsto (fun δ : ℝ => Real.exp (-c / Real.sqrt δ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := h0.mul (unscale_exponential hc)
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with δ hδ
    exact mul_inv_cancel_left₀ hδ.ne' _
  have hlim : Tendsto (fun δ => C * (Real.sqrt δ * (2*S+B)) +
      S * (M * Real.exp (-c / Real.sqrt δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((h0.sqrt).mul_const (2*S+B)).const_mul C).add
      ((hx.const_mul M).const_mul S))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hg] with δ hδ
    exact intervalIntegral.integral_nonneg_of_ae_restrict hS hδ.2
  filter_upwards [hp, h0.eventually (gt_mem_nhds zero_lt_one), hg, ha, hu]
      with δ hδ hδ1 hgi hai hui
  have hi : IntervalIntegrable (fun s => C * (δ * (1 + a δ s))) volume 0 S :=
    ((intervalIntegrable_const.add hai.1).const_mul δ).const_mul C
  have hm := intervalIntegral.integral_mono_ae_restrict hS hgi.1
    (hi.add (intervalIntegrable_const (c := M * Real.exp (-c / Real.sqrt δ)))) hui
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hm
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (integrated_gradient hδ.le hδ1.le hS hai.1 hai.2.1 hai.2.2) hC) _)

end LocalizedBoundary
