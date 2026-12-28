module

public import SingleControl.PulseEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spatial primitive for a pulse of arbitrary integral

Only continuity of the time profile enters the finite rectangle calculation
in the cell equation. The tail identification uses the exponential decay
of the cell, including for nonzero total input.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cell
open Set MeasureTheory Filter Topology Real

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

theorem flow_cont_of_continuous (hb : Continuous b) : Continuous (Function.uncurry c.flow) :=
  (c.contZ.add ((continuous_const.mul
    (hb.comp continuous_fst)).mul c.cont)).neg

theorem U_cont_of_continuous (hb : Continuous b) : Continuous (Function.uncurry c.U) := by
  have hc : Continuous (Function.uncurry
      (fun (p : ℝ × ℝ) (s : ℝ) => c.flow s p.2)) :=
    (c.flow_cont_of_continuous hb).comp (continuous_snd.prodMk continuous_fst.snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_fst

theorem U_time_of_continuous (hb : Continuous b) (t z : ℝ) :
    HasDerivAt (fun s => c.U s z) (c.flow t z) t := by
  have hc : Continuous (fun s => c.flow s z) :=
    (c.flow_cont_of_continuous hb).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem U_identity_of_continuous (hb : Continuous b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) :
    c.U t z = c.U t 0 - ∫ y in (0:ℝ)..z, c.H t y := by
  have h₁ : (∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..z, -c.Ht s y) = c.U t z - c.U t 0 := by
    unfold U
    have hfc := c.flow_cont_of_continuous hb
    have hfc' (y : ℝ) : Continuous (fun s => c.flow s y) :=
      hfc.comp (continuous_id.prodMk continuous_const)
    rw [← intervalIntegral.integral_sub ((hfc' _).intervalIntegrable _ _)
      ((hfc' _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    have hc : Continuous (fun y => -c.Ht s y) :=
      (c.contT.comp (continuous_const.prodMk continuous_id)).neg
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz
      (f := c.flow s) (hfc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => c.flow_space ⟨hs.1,hs.2.trans ht.2⟩ hy.1) (hc.intervalIntegrable _ _)
  rw [rectangle (f := fun s y => -c.Ht s y) c.contT.neg ht.1 hz] at h₁
  have h₂ : (∫ y in (0:ℝ)..z, ∫ s in (0:ℝ)..t, -c.Ht s y) =
      -(∫ y in (0:ℝ)..z, c.H t y) := by
    rw [← intervalIntegral.integral_neg,intervalIntegral.integral_of_le hz,
      intervalIntegral.integral_of_le hz]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hc : Continuous (fun s => c.Ht s y) :=
      c.contT.comp (continuous_id.prodMk continuous_const)
    change (∫ s in (0:ℝ)..t, -c.Ht s y) = -c.H t y
    rw [intervalIntegral.integral_neg (f := fun s => c.Ht s y),intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => c.H s y) ht.1
      (c.cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => c.time s ⟨hs.1,hs.2.trans_le ht.2⟩ y hy.1) (hc.intervalIntegrable _ _),
      c.init y hy.1.le,sub_zero]
  rw [h₂] at h₁
  linarith

theorem U_space_of_continuous (hb : Continuous b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (c.U t) (-c.H t z) z := by
  have hc := c.H_cont t
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub
    (c.U t 0)
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hz).mono fun _ hy =>
    c.U_identity_of_continuous hb ht hy.le)

theorem U_tail_of_continuous (hb : Continuous b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    c.U t z = ∫ y in Ioi z, c.H t y := by
  have hi : IntegrableOn (c.H t) (Ioi z) := by
    apply ((integrableOn_exp_neg_Ioi z).const_mul c.C).mono'
      (c.H_cont t).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      (c.decay t ht y (hz.trans hy.out.le)).1
  have hc : Continuous (c.U t) := (c.U_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := c.U t) (f' := fun y => -c.H t y) hc.continuousWithinAt
    (fun y hy => c.U_space_of_continuous hb ht (hz.trans_lt hy.out)) hi.neg
    (decay_tendsto fun y hy => c.U_bound ht hy)
  rw [integral_neg,zero_sub] at h
  exact (neg_injective h).symm

theorem moment_eq_of_continuous (hb : Continuous b) :
    c.moment = ∫ z in Ioi (0:ℝ), c.U 1 z := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hc : Continuous (c.U 1) := (c.U_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (c.U 1) (Ioi (0:ℝ)) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul c.K).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      c.U_bound h1 hy.out.le
  have hl : Tendsto (fun z => z * c.U 1 z) atTop (𝓝 0) := by
    have h1' : ∀ᶠ z : ℝ in atTop, ‖z * c.U 1 z‖ ≤ c.K * (z * exp (-z)) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hz,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (c.U_bound h1 hz) hz
    apply squeeze_zero_norm' h1'
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul c.K
  have hd (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun y => y * c.U 1 y) (c.U 1 z - z * c.H 1 z) z := by
    simpa [mul_neg,sub_eq_add_neg] using! (hasDerivAt_id' z).mul (c.U_space_of_continuous hb h1 hz.out)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (continuous_id.mul hc).continuousWithinAt
    hd (hi.sub c.moment_integrable) hl
  rw [integral_sub hi c.moment_integrable,Pi.mul_apply,id_eq,zero_mul,sub_zero] at h
  exact (sub_eq_zero.mp h).symm

end SingleControl.Pulse.Cell
