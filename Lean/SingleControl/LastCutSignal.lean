module
public import SingleControl.LastCutCompact
public import Boundary.ControlledScalar
public import Boundary.PulseFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Negative smooth control and the outward lift -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


/-- In physical time the normal control has integral minus L. -/
def signal (L b δ t : ℝ) := -(L * Profiles.ρ ((t - (b-δ*1)) / δ)) / δ

theorem signal_smooth (L b δ : ℝ) : ContDiff ℝ ∞ (signal L b δ) :=
  ((contDiff_const.mul (Profiles.ρ_smooth.comp
    ((contDiff_id.sub contDiff_const).div_const _))).neg).div_const _

theorem signal_fast (L b : ℝ) (hδ : 0 < δ) (t : ℝ) :
    δ * signal L b δ (fastTime b 1 δ t) = -(L * Profiles.ρ t) := by
  rw [signal,fastTime,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne',
    mul_div_cancel₀ _ hδ.ne']

theorem signal_nonpos (hL : 0 ≤ L) (hδ : 0 < δ) (b t : ℝ) :
    signal L b δ t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hL (Profiles.ρ_nonneg _))) hδ.le

theorem signal_support (L b : ℝ) (hδ : 0 < δ) :
    tsupport (signal L b δ) ⊆ Icc (b-δ*1) b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hs : (t-(b-δ*1))/δ ∈ Ioo (0:ℝ) 1 :=
    Profiles.ρ_support.subset (show Profiles.ρ _ ≠ 0 by
      intro he
      exact ht (by rw [signal,he,mul_zero,neg_zero,zero_div]))
  have hlo := (lt_div_iff₀ hδ).mp hs.1
  have hhi := (div_lt_iff₀ hδ).mp hs.2
  constructor <;> linarith

theorem signal_integral (L b : ℝ) (hδ : 0 < δ) :
    (∫ t in b-δ*1..b, signal L b δ t) = -L := by
  rw [← fastTime_integral,← intervalIntegral.integral_const_mul]
  simp_rw [signal_fast L b hδ]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  exact congrArg Neg.neg (clock_one L)

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c}

abbrev outward (w : HarmonicLifts c) := reverse (Pulse.firstFlow w)

theorem signal_split (l : TraceLifts w) (L b : ℝ) (hδ : 0 < δ)
    (z : ℝ → Scalar Ω) (t : ℝ) :
    let τ := fastTime b 1 δ t
    ∀ᵐ y ∂μ, ((δ • (l.motion (signal L b δ) 0 z τ).val 0 : H Ω) y) -
      speed (-(Pulse.firstFlow w).Z) L t y = δ • curlVelocity w.mean.dom (z τ) y := by
  intro τ
  let X₀ := l.velocity.first.val 0
  let K := curlVelocity w.mean.dom
  have he : δ • (l.motion (signal L b δ) 0 z τ).val 0 =
      -(L * Profiles.ρ t) • X₀ + δ • K (z τ) := by
    change δ • (signal L b δ τ • X₀ + (0:ℝ) • l.velocity.second.val 0 +
      K (z τ + (0:ℝ) • l.scalar.value)) = _
    rw [zero_smul,zero_smul,add_zero,add_zero,smul_add,← mul_smul,signal_fast L b hδ]
  rw [he]
  filter_upwards [Lp.coeFn_add (-(L * Profiles.ρ t) • X₀) (δ • K (z τ)),
    Lp.coeFn_smul (-(L * Profiles.ρ t)) X₀,Lp.coeFn_smul δ (K (z τ)),
    l.first_ae,ae_restrict_mem w.mean.dom.isOpen.measurableSet] with y ha hx hk hv hy
  rw [ha,Pi.add_apply,hx,hk,Pi.smul_apply,Pi.smul_apply,speed,Pi.neg_apply,
    (Pulse.firstFlow w).agree _ (subset_closure hy)]
  change X₀ y = _ at hv
  rw [hv,show vector (-Extension.field w.first.ψ y) = -vector (Extension.field w.first.ψ y)
    from map_neg vectorEquiv _,smul_neg,neg_smul,add_sub_cancel_left]

end SingleControl.Cut
