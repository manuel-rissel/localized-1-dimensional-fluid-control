module

public import SingleControl.PulseGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first moment in an ordinary collar slot

At a fixed wall coordinate, the test includes the collar Jacobian. Its
inward derivative is minus its outward normal derivative. The result
uses an exponential bound on the packet and a bounded comparison error
in physical amplitude. The latter is required only inside the collar.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

variable {b : ℝ → ℝ} {r : ℝ}

/-- The physical amplitude at the end of the pulse, the test, and the
unscaled estimates used in the normal coordinate. -/
structure Layer (c : Cell b r) (a n C L δ κ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ) : Prop where
  measurable : ∀ ρ : ℝ, 0 < ρ → Measurable (P ρ)
  test : Measurable ξ
  vanishes : ξ 0 = 0
  normal : HasDerivAt ξ (-n) 0
  linear : ∀ d : ℝ, 0 < d → |ξ d| ≤ L*d
  tail : ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ d : ℝ, 0 < d →
    |P ρ d| ≤ C / ρ * exp (-κ * (d/ρ))
  comparison : ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ d : ℝ, 0 < d → d < δ →
    |P ρ d - a/ρ * c.H 1 (d/ρ)| ≤ C

namespace Layer

variable {c : Cell b r} {a n C L δ κ : ℝ} {P : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (h : Layer c a n C L δ κ P ξ)

def envelope (C L κ z : ℝ) : ℝ := C * L * (z * exp (-κ*z))

theorem envelope_integrable (C L : ℝ) {κ : ℝ} (hk : 0 < κ) :
    IntegrableOn (envelope C L κ) (Ioi 0) := by
  have he : IntegrableOn (fun z : ℝ => z * exp (-κ*z)) (Ioi (0:ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)) (p := (1:ℝ))
      (by norm_num) zero_lt_one hk)
  exact he.const_mul _

include h

theorem scaled_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < δ)
    {z : ℝ} (hz : 0 < z) :
    ‖P ρ (ρ*z) * ξ (ρ*z)‖ ≤ envelope C L κ z := by
  have ht := h.tail ρ hρ hρ' _ (mul_pos hρ hz)
  rw [mul_div_cancel_left₀ _ hρ.ne'] at ht
  rw [Real.norm_eq_abs,abs_mul]
  refine le_trans (mul_le_mul ht (h.linear _ (mul_pos hρ hz)) (abs_nonneg _)
    ((abs_nonneg _).trans ht)) (le_of_eq ?_)
  unfold envelope
  field_simp

theorem scaled_value (hδ : 0 < δ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ρ => ρ * P ρ (ρ*z)) (𝓝[>] 0) (𝓝 (a * c.H 1 z)) := by
  have ht : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun ρ : ℝ => ρ*z) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const z
  have hc : Tendsto (fun ρ : ℝ => ρ*C) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hc
  filter_upwards [Ioo_mem_nhdsGT hδ,hl.eventually (gt_mem_nhds hδ)] with ρ hρ hy
  have he := h.comparison ρ hρ.1 hρ.2 _ (mul_pos hρ.1 hz) hy
  rw [mul_div_cancel_left₀ _ hρ.1.ne'] at he
  have he' := mul_le_mul_of_nonneg_left he hρ.1.le
  nth_rw 1 [← abs_of_pos hρ.1] at he'
  rw [← abs_mul,mul_sub,← mul_assoc ρ (a/ρ),mul_div_cancel₀ _ hρ.1.ne'] at he'
  simpa [abs_of_pos hρ.1] using he'

theorem scaled_test (z : ℝ) :
    Tendsto (fun ρ => ξ (ρ*z) / ρ) (𝓝[>] 0) (𝓝 (-n*z)) := by
  have hd := h.normal.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const z) (zero_mul z).symm
  rw [one_mul] at hd
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.congr' ?_
  filter_upwards with ρ
  simp [slope_def_field,h.vanishes]

theorem scaled_product (hδ : 0 < δ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ρ => P ρ (ρ*z) * ξ (ρ*z)) (𝓝[>] 0)
      (𝓝 ((-a*n) * (z * c.H 1 z))) := by
  rw [show (-a*n)*(z*c.H 1 z) = (a * c.H 1 z)*(-n*z) by ring]
  refine ((h.scaled_value hδ hz).mul (h.scaled_test z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hp : 0 < ρ := hρ
  field_simp

theorem depth_pairing (hδ : 0 < δ) (hk : 0 < κ) :
    Tendsto (fun ρ => (∫ d in Ioi (0:ℝ), P ρ d * ξ d) / ρ)
      (𝓝[>] 0) (𝓝 (-a*n*c.moment)) := by
  have he : Tendsto (fun ρ => ∫ z in Ioi (0:ℝ), P ρ (ρ*z) * ξ (ρ*z))
      (𝓝[>] 0) (𝓝 (∫ z in Ioi (0:ℝ), (-a*n)*(z*c.H 1 z))) := by
    apply tendsto_integral_filter_of_dominated_convergence (envelope C L κ)
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact (((h.measurable ρ hρ).mul h.test).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.scaled_bound hρ.1 hρ.2 hz.out
    · exact envelope_integrable C L hk
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.scaled_product hδ hz.out
  rw [integral_const_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have eq := integral_comp_mul_left_Ioi (fun y => P ρ y * ξ y) 0 hρ.out
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at eq
  exact eq

theorem pairing_bound (hk : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < δ) :
    ‖(∫ d in Ioi (0:ℝ), P ρ d * ξ d) / ρ‖ ≤ ∫ z in Ioi (0:ℝ), envelope C L κ z := by
  have eq := integral_comp_mul_left_Ioi (fun y => P ρ y * ξ y) 0 hρ
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at eq
  rw [← eq]
  apply norm_integral_le_of_norm_le (envelope_integrable C L hk)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.scaled_bound hρ hρ' hz.out

end Layer

/-- The integrated normal moment for the whole wall, with a common
comparison and decay bound. The sign is the sign of the inward derivative. -/
theorem wall_pairing {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {r a n : S → ℝ} (c : ∀ s, Cell b (r s)) {C L δ κ : ℝ}
    (hδ : 0 < δ) (hk : 0 < κ) (P : ℝ → S → ℝ → ℝ) (ξ : S → ℝ → ℝ)
    (hp : ∀ ρ : ℝ, 0 < ρ → Measurable (Function.uncurry (P ρ)))
    (hx : Measurable (Function.uncurry ξ))
    (h : ∀ᵐ s ∂μ, Layer (c s) (a s) (n s) C L δ κ (fun ρ => P ρ s) (ξ s)) :
    Tendsto (fun ρ => (∫ s, ∫ d in Ioi (0:ℝ), P ρ s d * ξ s d ∂volume ∂μ) / ρ)
      (𝓝[>] 0) (𝓝 (-(∫ s, a s * (c s).moment * n s ∂μ))) := by
  conv => arg 1; intro ρ; rw [← integral_div]
  rw [← integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ z in Ioi (0:ℝ), Layer.envelope C L κ z)
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hm : StronglyMeasurable (Function.uncurry (fun s d => P ρ s d * ξ s d)) :=
      ((hp ρ hρ).mul hx).stronglyMeasurable
    exact (hm.integral_prod_right (ν := volume.restrict (Ioi (0:ℝ)))).measurable.div_const ρ
      |>.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    filter_upwards [h] with s hs using hs.pairing_bound hk hρ.1 hρ.2
  · exact integrable_const _
  · filter_upwards [h] with s hs
    rw [show -(a s * (c s).moment * n s) = -a s*n s*(c s).moment by ring]
    exact hs.depth_pairing hδ hk

end SingleControl.Pulse
