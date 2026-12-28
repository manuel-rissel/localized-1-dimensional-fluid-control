module

public import SingleControl.PulseCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The entropy calculation for the half-line problem

This is the sign step of the zero-integral pulse lemma. We first work on
a finite rectangle. The flux at depth R tends to the input times a scalar.
The exact identity at infinity also gives integrability of the nonnegative
entropy loss. At parameter zero the test is linear.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cell
open Set MeasureTheory Filter Topology Real

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

def factor (r : ℝ) : ℝ := if r = 0 then 1 else r

def density (r x : ℝ) : ℝ := if r = 0 then x else exp (r*x) - 1

theorem density_cont (r : ℝ) : Continuous (density r) := by
  unfold density
  by_cases h : r = 0
  · simpa [h] using! (continuous_id : Continuous (fun x : ℝ => x))
  · simp only [h,ite_false]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const

theorem density_lower (r x : ℝ) : factor r * x ≤ density r x := by
  by_cases h : r = 0
  · simp [factor,density,h]
  · simp only [factor,density,h,ite_false]
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)

def flux (t z : ℝ) : ℝ :=
  factor r * exp (r * c.U t z) * (b t - c.H t z)

def change (t z : ℝ) : ℝ :=
  factor r * exp (r * c.U t z) * c.flow t z

def loss (t z : ℝ) : ℝ := r^2 * exp (r * c.U t z) * c.H t z ^ 2

def cost (z : ℝ) : ℝ :=
  density r (c.U 1 z) + (∫ t in (0:ℝ)..1, c.loss t z) - factor r * c.U 1 z

theorem weight_cont (hb : Shape b) :
    Continuous (fun p : ℝ × ℝ => exp (r * c.U p.1 p.2)) :=
  Real.continuous_exp.comp (continuous_const.mul (c.U_cont hb))

theorem flux_cont (hb : Shape b) : Continuous (Function.uncurry c.flux) :=
  (continuous_const.mul (c.weight_cont hb)).mul
    ((hb.smooth.continuous.comp continuous_fst).sub c.cont)

theorem change_cont (hb : Shape b) : Continuous (Function.uncurry c.change) :=
  (continuous_const.mul (c.weight_cont hb)).mul (c.flow_cont hb)

theorem loss_cont (hb : Shape b) : Continuous (Function.uncurry c.loss) :=
  (continuous_const.mul (c.weight_cont hb)).mul (c.cont.pow 2)

theorem cost_cont (hb : Shape b) : Continuous c.cost := by
  have hu : Continuous (c.U 1) := (c.U_cont hb).comp (continuous_const.prodMk continuous_id)
  have hl : Continuous (fun z => ∫ t in (0:ℝ)..1, c.loss t z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => c.loss t z)
      ((c.loss_cont hb).comp (continuous_snd.prodMk continuous_fst)) continuous_const
  exact (((density_cont r).comp hu).add hl).sub (continuous_const.mul hu)

theorem cost_nonneg (z : ℝ) : 0 ≤ c.cost z := by
  have h : 0 ≤ ∫ t in (0:ℝ)..1, c.loss t z :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by unfold loss; positivity)
  exact sub_nonneg.mpr ((density_lower _ _).trans (le_add_of_nonneg_right h))

theorem cost_pos (hb : Shape b) (hne : b ≠ 0) (hr : r ≠ 0) : 0 < c.cost 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  have hmem : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hb.support (subset_tsupport b ht))
  have hc : Continuous (fun s => c.loss s 0) :=
    (c.loss_cont hb).comp (continuous_id.prodMk continuous_const)
  have hp : 0 < (∫ s in (0:ℝ)..1, c.loss s 0) := by
    apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
      (fun s _ => by unfold loss; positivity)
    refine ⟨t,hmem,?_⟩
    rw [loss,c.wall t hmem]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr) (exp_pos _)) (sq_pos_of_ne_zero ht)
  exact sub_pos.mpr ((density_lower _ _).trans_lt (lt_add_of_pos_right _ hp))

theorem density_time (hb : Shape b) (t z : ℝ) :
    HasDerivAt (fun s => density r (c.U s z)) (c.change t z) t := by
  by_cases hr : r = 0
  · subst r
    simpa [density,change,factor] using c.U_time hb t z
  · have hd := (((c.U_time hb t z).const_mul r).exp).sub_const 1
    simp only [density,change,factor,hr,ite_false]
    convert hd using 1
    ring

theorem flux_space (hb : Shape b) {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) :
    HasDerivAt (c.flux t) (c.change t z + c.loss t z) z := by
  have hd := ((((c.U_space hb ht hz).const_mul r).exp).const_mul (factor r)).fun_mul
    ((c.space t ht z hz).const_sub (b t))
  unfold flux change loss flow
  convert hd using 1
  unfold factor
  split
  · subst r
    ring
  · ring

theorem integrate_time (hb : Shape b) (z : ℝ) :
    (∫ t in (0:ℝ)..1, c.change t z + c.loss t z) =
      density r (c.U 1 z) + (∫ t in (0:ℝ)..1, c.loss t z) := by
  have hd : Continuous (fun t => c.change t z) :=
    (c.change_cont hb).comp (continuous_id.prodMk continuous_const)
  have hl : Continuous (fun t => c.loss t z) :=
    (c.loss_cont hb).comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => c.density_time hb t z)
      (hd.intervalIntegrable _ _)]
  have hz : density r (c.U 0 z) = 0 := by simp [U,density]
  rw [hz,sub_zero]

theorem integrate_space (hb : Shape b) {t R : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.change t z + c.loss t z) = c.flux t R := by
  have hc : Continuous (c.flux t) :=
    (c.flux_cont hb).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun z => c.change t z + c.loss t z) :=
    ((c.change_cont hb).add (c.loss_cont hb)).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc.continuousOn
    (fun z hz => c.flux_space hb ht hz.1) (hd.intervalIntegrable _ _)]
  simp [flux,c.wall t ht]

/-- Finite-depth identity before passing to the half-line. -/
theorem rectangle_balance (hb : Shape b) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.cost z) =
      (∫ t in (0:ℝ)..1, c.flux t R) - factor r * (∫ z in (0:ℝ)..R, c.U 1 z) := by
  have hu : Continuous (c.U 1) := (c.U_cont hb).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (Function.uncurry (fun t z => c.change t z + c.loss t z)) :=
    (c.change_cont hb).add (c.loss_cont hb)
  have hdc : Continuous (fun z => ∫ t in (0:ℝ)..1, c.change t z + c.loss t z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => c.change t z + c.loss t z)
      (hd.comp (continuous_snd.prodMk continuous_fst)) continuous_const
  simp_rw [cost,← c.integrate_time hb]
  rw [intervalIntegral.integral_sub (hdc.intervalIntegrable _ _)
    ((show Continuous (fun z => factor r * c.U 1 z) from continuous_const.mul hu).intervalIntegrable _ _),intervalIntegral.integral_const_mul,← rectangle hd zero_le_one hR]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => c.integrate_space hb ht hR

theorem flux_bound {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    |c.flux t z| ≤ |factor r| * exp (|r| * c.K) * (c.C+c.C) := by
  have he : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hC := c.nonneg
  have hK : 0 ≤ c.K := by unfold K; positivity
  have hb := (c.decay t ht 0 le_rfl).1
  rw [c.wall t ht,neg_zero,exp_zero,mul_one] at hb
  have hH := (c.decay t ht z hz).1.trans (mul_le_of_le_one_right hC he)
  have hU := (c.U_bound ht hz).trans (mul_le_of_le_one_right hK he)
  have hru : r * c.U t z ≤ |r| * c.K := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hU (abs_nonneg _)
  rw [flux,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hru) (abs_nonneg _))
    ((abs_sub _ _).trans (add_le_add hb hH)) (abs_nonneg _) (by positivity)

theorem flux_limit (hb : Shape b) :
    Tendsto (fun R => ∫ t in (0:ℝ)..1, c.flux t R) atTop (𝓝 0) := by
  have hz : (∫ t in (0:ℝ)..1, factor r * b t) = 0 := by
    rw [intervalIntegral.integral_const_mul,show (∫ t in (0:ℝ)..1, b t) = 0 from hb.zero,mul_zero]
  conv_rhs => rw [← hz]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => |factor r| * exp (|r| * c.K) * (c.C+c.C))
  · exact Eventually.of_forall fun _ =>
      ((c.flux_cont hb).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      c.flux_bound (Ioc_subset_Icc_self ht) hz
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have h₁ : Tendsto (c.U t) atTop (𝓝 0) := decay_tendsto fun _ hy => c.U_bound ht' hy
    have h₂ : Tendsto (c.H t) atTop (𝓝 0) := decay_tendsto fun y hy => (c.decay t ht' y hy).1
    simpa [flux] using
      ((Real.continuous_exp.continuousAt.tendsto.comp
        (h₁.const_mul r)).const_mul (factor r)).mul (h₂.const_sub (b t))

theorem cost_limit (hb : Shape b) :
    Tendsto (fun R => ∫ z in (0:ℝ)..R, c.cost z) atTop (𝓝 (-(factor r * c.moment))) := by
  have hc : Continuous (c.U 1) := (c.U_cont hb).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (c.U 1) (Ioi (0:ℝ)) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul c.K).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      c.U_bound ⟨zero_le_one,le_rfl⟩ hy.out.le
  rw [c.moment_eq hb,← zero_sub]
  refine ((c.flux_limit hb).sub
    ((intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id).const_mul (factor r))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz using (c.rectangle_balance hb hz).symm

/-- Entropy balance with the two nonnegative losses combined in a single
integrand. The integration in time is performed first. -/
theorem entropy (hb : Shape b) :
    IntegrableOn c.cost (Ioi (0:ℝ)) ∧
    (∫ z in Ioi (0:ℝ), c.cost z) = -(factor r * c.moment) := by
  have hc := c.cost_cont hb
  have hd : ∀ z ∈ Ici (0:ℝ), HasDerivAt (primitive c.cost) (c.cost z) z :=
    fun z _ => intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun z _ => c.cost_nonneg z) (c.cost_limit hb),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun z _ => c.cost_nonneg z) (c.cost_limit hb)]
  simp [primitive]

theorem moment_zero (c : Cell b 0) (hb : Shape b) : c.moment = 0 := by
  have h := (c.entropy hb).2
  simpa [cost,loss,density,factor] using h.symm

/-- Strict sign from nonzero boundary data and zero time integral. -/
theorem moment_sign (hb : Shape b) (hne : b ≠ 0) (hr : r ≠ 0) : r * c.moment < 0 := by
  have h := intervalIntegral.integral_pos zero_lt_one (c.cost_cont hb).continuousOn
    (fun z _ => c.cost_nonneg z) ⟨0,⟨le_rfl,zero_le_one⟩,c.cost_pos hb hne hr⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  obtain ⟨hi,he⟩ := c.entropy hb
  have hp := h.trans_le (setIntegral_mono_set hi (Eventually.of_forall c.cost_nonneg)
    (Eventually.of_forall (fun _ h => h.1)))
  simp only [he,factor,hr,ite_false,neg_pos] at hp
  exact hp

end SingleControl.Pulse.Cell
