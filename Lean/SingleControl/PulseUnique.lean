module

public import SingleControl.PulseCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniqueness and reversal of half-line pulses

We integrate the energy of the difference of two classical solutions
on a finite strip. Its only possible gain is the flux through the
artificial far boundary, which vanishes in the limit.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

variable {b : ℝ → ℝ} {r : ℝ}

theorem Shape.neg (hb : Shape b) : Shape (-b) := by
  refine ⟨hb.smooth.neg,?_,?_⟩
  · simpa using hb.support
  · simp only [primitive,Pi.neg_apply,intervalIntegral.integral_neg,show
      (∫ t in (0:ℝ)..1, b t) = 0 from hb.zero,neg_zero]

namespace Cell

variable (c d : Cell b r)

/-- Reversing both the input and the parameter keeps the drift unchanged. -/
def reverse (u : Cell b (-r)) : Cell (-b) r where
  H t z := -u.H t z
  Hz t z := -u.Hz t z
  Ht t z := -u.Ht t z
  cont := u.cont.neg
  contZ := u.contZ.neg
  contT := u.contT.neg
  init := fun z hz => by rw [u.init z hz,neg_zero]
  wall := fun t ht => by rw [u.wall t ht,Pi.neg_apply]
  space := fun t ht z hz => (u.space t ht z hz).neg
  pde := by
    intro t ht z hz
    convert (u.pde t ht z hz).neg using 1
    rw [Pi.neg_apply]
    ring
  time := fun t ht z hz => (u.time t ht z hz).neg
  C := u.C
  nonneg := u.nonneg
  decay := fun t ht z hz => by simpa only [abs_neg] using u.decay t ht z hz

theorem reverse_moment (u : Cell b (-r)) :
    (reverse u).moment = -u.moment := by
  simp only [moment,reverse,mul_neg,integral_neg]

def difference (t z : ℝ) : ℝ := c.H t z - d.H t z

def energyRate (t z : ℝ) : ℝ :=
  2 * c.difference d t z * (c.Ht t z - d.Ht t z)

def energyFlux (t z : ℝ) : ℝ :=
  2 * c.difference d t z * (c.Hz t z - d.Hz t z) +
    r * b t * c.difference d t z ^ 2

theorem difference_cont : Continuous (Function.uncurry (c.difference d)) :=
  c.cont.sub d.cont

theorem energyRate_cont : Continuous (Function.uncurry (c.energyRate d)) :=
  (continuous_const.mul (c.difference_cont d)).mul (c.contT.sub d.contT)

theorem energyFlux_cont (hb : Shape b) : Continuous (Function.uncurry (c.energyFlux d)) :=
  ((continuous_const.mul (c.difference_cont d)).mul (c.contZ.sub d.contZ)).add
    ((continuous_const.mul (hb.smooth.continuous.comp continuous_fst)).mul
      ((c.difference_cont d).pow 2))

theorem energy_time {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) :
    HasDerivAt (fun s => (c.difference d s z)^2) (c.energyRate d t z) t := by
  simpa [energyRate,difference] using!
    ((c.time t ht z hz).sub (d.time t ht z hz)).pow 2

theorem energy_space {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) :
    HasDerivAt (c.energyFlux d t)
      (c.energyRate d t z + 2 * (c.Hz t z - d.Hz t z)^2) z := by
  have hw := (c.space t ht z hz).sub (d.space t ht z hz)
  have hd := (c.pde t ht z hz).sub (d.pde t ht z hz)
  have h := ((hw.const_mul 2).fun_mul hd).add ((hw.pow 2).const_mul (r*b t))
  unfold energyFlux energyRate difference
  convert h using 1
  simp only [Pi.sub_apply]
  push_cast
  ring

theorem energy_space_le (hb : Shape b) {t R : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.energyRate d t z) ≤ c.energyFlux d t R := by
  have hc : Continuous (c.energyFlux d t) :=
    (c.energyFlux_cont d hb).comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (c.energyRate d t) :=
    (c.energyRate_cont d).comp (continuous_const.prodMk continuous_id)
  have hx : Continuous (fun z => c.energyRate d t z + 2 * (c.Hz t z - d.Hz t z)^2) :=
    hv.add (continuous_const.mul
      (((c.contZ.sub d.contZ).comp (continuous_const.prodMk continuous_id)).pow 2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc.continuousOn
    (fun z hz => c.energy_space d ht hz.1) (hx.intervalIntegrable 0 R)
  have h₀ : c.energyFlux d t 0 = 0 := by simp [energyFlux,difference,c.wall t ht,d.wall t ht]
  rw [h₀,sub_zero] at h
  rw [← h]
  exact intervalIntegral.integral_mono_on hR (hv.intervalIntegrable _ _)
    (hx.intervalIntegrable _ _) fun _ _ => le_add_of_nonneg_right (by positivity)

theorem energy_strip (hb : Shape b) {t R : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.difference d t z ^ 2) ≤ ∫ s in (0:ℝ)..t, c.energyFlux d s R := by
  have he : (∫ z in (0:ℝ)..R, c.difference d t z ^ 2) =
      ∫ z in (0:ℝ)..R, ∫ s in (0:ℝ)..t, c.energyRate d s z := by
    rw [intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    have hc : Continuous (fun s => c.energyRate d s z) :=
      (c.energyRate_cont d).comp (continuous_id.prodMk continuous_const)
    have hw : Continuous (fun s => c.difference d s z ^ 2) :=
      ((c.difference_cont d).comp (continuous_id.prodMk continuous_const)).pow 2
    have hy := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hw.continuousOn
      (fun s hs => c.energy_time d ⟨hs.1,hs.2.trans_le ht.2⟩ hz.1)
      (hc.intervalIntegrable 0 t)
    simpa [difference,c.init z hz.1.le,d.init z hz.1.le] using! hy.symm
  rw [he,← rectangle (c.energyRate_cont d) ht.1 hR]
  have hc : Continuous (fun s => ∫ z in (0:ℝ)..R, c.energyRate d s z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (c.energyRate_cont d) continuous_const
  have hf : Continuous (fun s => c.energyFlux d s R) :=
    (c.energyFlux_cont d hb).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (fun s hs => c.energy_space_le d hb ⟨hs.1,hs.2.trans ht.2⟩ hR)

theorem energyFlux_limit (hb : Shape b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun R => ∫ s in (0:ℝ)..t, c.energyFlux d s R) atTop (𝓝 0) := by
  have hC := c.nonneg
  have hD := d.nonneg
  let M := 2 * (c.C+d.C) * (c.C+d.C) + |r| * c.C * (c.C+d.C)^2
  have hh : (0:ℝ) = ∫ _s in Ioc (0:ℝ) t, (0:ℝ) := by simp
  conv_rhs => rw [hh]
  simp only [intervalIntegral.integral_of_le ht.1]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun _ =>
      ((c.energyFlux_cont d hb).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.trans ht.2⟩
    have he : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    have h₁ := mul_le_of_le_one_right hC he
    have h₂ := mul_le_of_le_one_right hD he
    obtain ⟨h₃,h₄⟩ := c.decay s hs' z hz
    obtain ⟨h₅,h₆⟩ := d.decay s hs' z hz
    have h₇ : |c.difference d s z| ≤ c.C+d.C :=
      (abs_sub _ _).trans (add_le_add (h₃.trans h₁) (h₅.trans h₂))
    have h₈ := (abs_sub _ _).trans (add_le_add (h₄.trans h₁) (h₆.trans h₂))
    have h₉ := (c.decay s hs' 0 le_rfl).1
    rw [c.wall s hs',neg_zero,exp_zero,mul_one] at h₉
    rw [Real.norm_eq_abs,energyFlux]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left h₇ (by norm_num : (0:ℝ) ≤ 2)) h₈
        (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left h₉ (abs_nonneg _))
        (pow_le_pow_left₀ (abs_nonneg _) h₇ 2) (sq_nonneg _) (by positivity))
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.trans ht.2⟩
    have hw : Tendsto (c.difference d s) atTop (𝓝 0) := by
      simpa [difference] using!
        (decay_tendsto (f := c.H s) fun z hz => (c.decay s hs' z hz).1).sub
          (decay_tendsto (f := d.H s) fun z hz => (d.decay s hs' z hz).1)
    have hx :=
      (decay_tendsto (f := c.Hz s) fun z hz => (c.decay s hs' z hz).2).sub
        (decay_tendsto (f := d.Hz s) fun z hz => (d.decay s hs' z hz).2)
    simpa [energyFlux] using ((hw.const_mul 2).mul hx).add ((hw.pow 2).const_mul (r*b s))

theorem unique (hb : Shape b) {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    c.H t z = d.H t z := by
  have hc : Continuous (fun y => c.difference d t y ^ 2) :=
    ((c.difference_cont d).comp (continuous_const.prodMk continuous_id)).pow 2
  by_contra h
  have hp : 0 < (∫ y in (0:ℝ)..z+1, c.difference d t y ^ 2) :=
    intervalIntegral.integral_pos (by linarith) hc.continuousOn (fun y _ => sq_nonneg _)
      ⟨z,⟨hz,by linarith⟩,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
  apply (not_le_of_gt hp)
  apply ge_of_tendsto (c.energyFlux_limit d hb ht)
  filter_upwards [eventually_ge_atTop (z+1)] with R hR
  exact (intervalIntegral.integral_mono_interval le_rfl (by linarith : 0 ≤ z+1) hR
    (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable 0 R)).trans
      (c.energy_strip d hb ht (by linarith))

theorem moment_unique (hb : Shape b) : c.moment = d.moment := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  exact congrArg (z * ·) (c.unique d hb ⟨zero_le_one,le_rfl⟩ hz.out.le)

/-- The reflection rule used to pass from positive to negative rays. -/
theorem sign_reversal (hb : Shape b) (u : Cell b (-r)) (v : Cell (-b) r) :
    v.moment = -u.moment :=
  (v.moment_unique (reverse u) hb.neg).trans (reverse_moment u)

end Cell
end SingleControl.Pulse
