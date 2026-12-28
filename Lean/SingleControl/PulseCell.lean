module

public import SingleControl.Pulse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The half-line cell and the primitive in space

The sign computation uses a classical solution with exponential decay.
Existence and parameter regularity of these solutions are separate questions.
The primitive is built by integrating the flux in time. Integrating the PDE
over a finite rectangle proves that it agrees with the spatial tail integral.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

/-- The scalar half-line problem at one fixed parameter.
The continuous extensions outside the slab carry no PDE conditions. -/
structure Cell (b : ℝ → ℝ) (r : ℝ) where
  H : ℝ → ℝ → ℝ
  Hz : ℝ → ℝ → ℝ
  Ht : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry H)
  contZ : Continuous (Function.uncurry Hz)
  contT : Continuous (Function.uncurry Ht)
  init : ∀ z : ℝ, 0 ≤ z → H 0 z = 0
  wall : ∀ t ∈ Icc (0:ℝ) 1, H t 0 = b t
  space : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (H t) (Hz t z) z
  pde : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 < z →
    HasDerivAt (Hz t) (Ht t z - r * b t * Hz t z) z
  time : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : ℝ, 0 < z → HasDerivAt (fun s => H s z) (Ht t z) t
  C : ℝ
  nonneg : 0 ≤ C
  decay : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
    |H t z| ≤ C * exp (-z) ∧ |Hz t z| ≤ C * exp (-z)

namespace Cell

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

/-- The first moment in the half-line problem. -/
def moment : ℝ := ∫ z in Ioi (0:ℝ), z * c.H 1 z

def flow (t z : ℝ) : ℝ := -(c.Hz t z + r * b t * c.H t z)

def U (t z : ℝ) : ℝ := ∫ s in (0:ℝ)..t, c.flow s z

theorem H_cont (t : ℝ) : Continuous (c.H t) :=
  c.cont.comp (continuous_const.prodMk continuous_id)

theorem flow_cont (hb : Shape b) : Continuous (Function.uncurry c.flow) :=
  (c.contZ.add ((continuous_const.mul
    (hb.smooth.continuous.comp continuous_fst)).mul c.cont)).neg

theorem U_cont (hb : Shape b) : Continuous (Function.uncurry c.U) := by
  have hc : Continuous (Function.uncurry
      (fun (p : ℝ × ℝ) (s : ℝ) => c.flow s p.2)) :=
    (c.flow_cont hb).comp (continuous_snd.prodMk continuous_fst.snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_fst

theorem U_time (hb : Shape b) (t z : ℝ) :
    HasDerivAt (fun s => c.U s z) (c.flow t z) t := by
  have hc : Continuous (fun s => c.flow s z) :=
    (c.flow_cont hb).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Fubini on a finite rectangle, in interval-integral notation. -/
theorem rectangle {f : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry f))
    {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    (∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..z, f s y) =
      ∫ y in (0:ℝ)..z, ∫ s in (0:ℝ)..t, f s y := by
  simp only [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hz]
  apply integral_integral_swap (f := f)
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem flow_space {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (c.flow t) (-c.Ht t z) z := by
  have h := ((c.pde t ht z hz).add
    ((c.space t ht z hz).const_mul (r * b t))).neg
  rwa [sub_add_cancel] at h

theorem U_identity (hb : Shape b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) :
    c.U t z = c.U t 0 - ∫ y in (0:ℝ)..z, c.H t y := by
  have h₁ : (∫ s in (0:ℝ)..t, ∫ y in (0:ℝ)..z, -c.Ht s y) = c.U t z - c.U t 0 := by
    unfold U
    have hfc := c.flow_cont hb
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

theorem U_space (hb : Shape b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (c.U t) (-c.H t z) z := by
  have hc := c.H_cont t
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub
    (c.U t 0)
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hz).mono fun _ hy =>
    c.U_identity hb ht hy.le)

def K : ℝ := c.C + |r| * c.C * c.C

theorem flow_bound {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.flow t z| ≤ c.K * exp (-z) := by
  have hb := (c.decay t ht 0 le_rfl).1
  rw [c.wall t ht,neg_zero,exp_zero,mul_one] at hb
  obtain ⟨hh,hd⟩ := c.decay t ht z hz
  rw [flow,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,K,add_mul,mul_assoc (|r| * c.C)]
  exact add_le_add hd (mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    hh (abs_nonneg _) (mul_nonneg (abs_nonneg _) c.nonneg))

theorem U_bound {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.U t z| ≤ c.K * exp (-z) := by
  have h : ‖c.U t z‖ ≤ c.K * exp (-z) * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    intro s hs
    exact c.flow_bound ⟨hs.1.le,hs.2.trans ht.2⟩ hz
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at h
  have hc := c.nonneg
  exact h.trans (mul_le_of_le_one_right (by unfold K; positivity) ht.2)

theorem decay_tendsto {f : ℝ → ℝ} {C : ℝ} (h : ∀ z : ℝ, 0 ≤ z → |f z| ≤ C * exp (-z)) :
    Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨0,fun z hz => h z hz⟩) ?_
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C

theorem U_tail (hb : Shape b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    c.U t z = ∫ y in Ioi z, c.H t y := by
  have hi : IntegrableOn (c.H t) (Ioi z) := by
    apply ((integrableOn_exp_neg_Ioi z).const_mul c.C).mono'
      (c.H_cont t).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      (c.decay t ht y (hz.trans hy.out.le)).1
  have hc : Continuous (c.U t) := (c.U_cont hb).comp (continuous_const.prodMk continuous_id)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := c.U t) (f' := fun y => -c.H t y) hc.continuousWithinAt
    (fun y hy => c.U_space hb ht (hz.trans_lt hy.out)) hi.neg
    (decay_tendsto fun y hy => c.U_bound ht hy)
  rw [integral_neg,zero_sub] at h
  exact (neg_injective h).symm

theorem moment_integrable : IntegrableOn (fun z => z * c.H 1 z) (Ioi (0:ℝ)) := by
  have he : IntegrableOn (fun z : ℝ => z * exp (-z)) (Ioi (0:ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_rpow (s := (1:ℝ)) (p := (1:ℝ))
      (by norm_num) zero_lt_one)
  apply (he.const_mul c.C).mono' (continuous_id.mul (c.H_cont 1)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,Pi.mul_apply,id_eq,abs_mul,abs_of_pos hz.out,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (c.decay 1 ⟨zero_le_one,le_rfl⟩ z hz.out.le).1 hz.out.le

theorem moment_eq (hb : Shape b) :
    c.moment = ∫ z in Ioi (0:ℝ), c.U 1 z := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hc : Continuous (c.U 1) := (c.U_cont hb).comp (continuous_const.prodMk continuous_id)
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
    simpa [mul_neg,sub_eq_add_neg] using! (hasDerivAt_id' z).mul (c.U_space hb h1 hz.out)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (continuous_id.mul hc).continuousWithinAt
    hd (hi.sub c.moment_integrable) hl
  rw [integral_sub hi c.moment_integrable,Pi.mul_apply,id_eq,zero_mul,sub_zero] at h
  exact (sub_eq_zero.mp h).symm

end Cell
end SingleControl.Pulse
