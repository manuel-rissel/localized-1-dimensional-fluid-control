module

public import SingleControl.Theorems.CellPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy balance with the full boundary input

The flux at infinity contributes the time integral of the prescribed
trace times the test factor. A linear test at zero drift gives the
value at zero directly. All estimates apply before imposing cancellation.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cell
open Set MeasureTheory Filter Topology Real

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

theorem weight_cont_of_continuous (hb : Continuous b) :
    Continuous (fun p : ℝ × ℝ => exp (r * c.U p.1 p.2)) :=
  Real.continuous_exp.comp (continuous_const.mul (c.U_cont_of_continuous hb))

theorem flux_cont_of_continuous (hb : Continuous b) : Continuous (Function.uncurry c.flux) :=
  (continuous_const.mul (c.weight_cont_of_continuous hb)).mul
    ((hb.comp continuous_fst).sub c.cont)

theorem change_cont_of_continuous (hb : Continuous b) : Continuous (Function.uncurry c.change) :=
  (continuous_const.mul (c.weight_cont_of_continuous hb)).mul (c.flow_cont_of_continuous hb)

theorem loss_cont_of_continuous (hb : Continuous b) : Continuous (Function.uncurry c.loss) :=
  (continuous_const.mul (c.weight_cont_of_continuous hb)).mul (c.cont.pow 2)

theorem cost_cont_of_continuous (hb : Continuous b) : Continuous c.cost := by
  have hu : Continuous (c.U 1) := (c.U_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have hl : Continuous (fun z => ∫ t in (0:ℝ)..1, c.loss t z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => c.loss t z)
      ((c.loss_cont_of_continuous hb).comp (continuous_snd.prodMk continuous_fst)) continuous_const
  exact (((density_cont r).comp hu).add hl).sub (continuous_const.mul hu)

theorem cost_pos_of_continuous (hb : Continuous b) {t : ℝ} (hmem : t ∈ Icc (0:ℝ) 1)
    (ht : b t ≠ 0) (hr : r ≠ 0) : 0 < c.cost 0 := by
  have hc : Continuous (fun s => c.loss s 0) :=
    (c.loss_cont_of_continuous hb).comp (continuous_id.prodMk continuous_const)
  have hp : 0 < (∫ s in (0:ℝ)..1, c.loss s 0) := by
    apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
      (fun s _ => by unfold loss; positivity)
    refine ⟨t,hmem,?_⟩
    rw [loss,c.wall t hmem]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr) (exp_pos _)) (sq_pos_of_ne_zero ht)
  exact sub_pos.mpr ((density_lower _ _).trans_lt (lt_add_of_pos_right _ hp))

theorem density_time_of_continuous (hb : Continuous b) (t z : ℝ) :
    HasDerivAt (fun s => density r (c.U s z)) (c.change t z) t := by
  by_cases hr : r = 0
  · subst r
    simpa [density,change,factor] using c.U_time_of_continuous hb t z
  · have hd := (((c.U_time_of_continuous hb t z).const_mul r).exp).sub_const 1
    simp only [density,change,factor,hr,ite_false]
    convert hd using 1
    ring

theorem flux_space_of_continuous (hb : Continuous b) {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) :
    HasDerivAt (c.flux t) (c.change t z + c.loss t z) z := by
  have hd := ((((c.U_space_of_continuous hb ht hz).const_mul r).exp).const_mul (factor r)).fun_mul
    ((c.space t ht z hz).const_sub (b t))
  unfold flux change loss flow
  convert hd using 1
  unfold factor
  split
  · subst r
    ring
  · ring

theorem integrate_time_of_continuous (hb : Continuous b) (z : ℝ) :
    (∫ t in (0:ℝ)..1, c.change t z + c.loss t z) =
      density r (c.U 1 z) + (∫ t in (0:ℝ)..1, c.loss t z) := by
  have hd : Continuous (fun t => c.change t z) :=
    (c.change_cont_of_continuous hb).comp (continuous_id.prodMk continuous_const)
  have hl : Continuous (fun t => c.loss t z) :=
    (c.loss_cont_of_continuous hb).comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => c.density_time_of_continuous hb t z)
      (hd.intervalIntegrable _ _)]
  have hz : density r (c.U 0 z) = 0 := by simp [U,density]
  rw [hz,sub_zero]

theorem integrate_space_of_continuous (hb : Continuous b) {t R : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.change t z + c.loss t z) = c.flux t R := by
  have hc : Continuous (c.flux t) :=
    (c.flux_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun z => c.change t z + c.loss t z) :=
    ((c.change_cont_of_continuous hb).add (c.loss_cont_of_continuous hb)).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc.continuousOn
    (fun z hz => c.flux_space_of_continuous hb ht hz.1) (hd.intervalIntegrable _ _)]
  simp [flux,c.wall t ht]

/-- Finite-depth identity before passing to the half-line. -/
theorem rectangle_balance_of_continuous (hb : Continuous b) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in (0:ℝ)..R, c.cost z) =
      (∫ t in (0:ℝ)..1, c.flux t R) - factor r * (∫ z in (0:ℝ)..R, c.U 1 z) := by
  have hu : Continuous (c.U 1) := (c.U_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (Function.uncurry (fun t z => c.change t z + c.loss t z)) :=
    (c.change_cont_of_continuous hb).add (c.loss_cont_of_continuous hb)
  have hdc : Continuous (fun z => ∫ t in (0:ℝ)..1, c.change t z + c.loss t z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => c.change t z + c.loss t z)
      (hd.comp (continuous_snd.prodMk continuous_fst)) continuous_const
  simp_rw [cost,← c.integrate_time_of_continuous hb]
  rw [intervalIntegral.integral_sub (hdc.intervalIntegrable _ _)
    ((show Continuous (fun z => factor r * c.U 1 z) from continuous_const.mul hu).intervalIntegrable _ _),intervalIntegral.integral_const_mul,← rectangle hd zero_le_one hR]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => c.integrate_space_of_continuous hb ht hR

theorem flux_limit_of_continuous (hb : Continuous b) :
    Tendsto (fun R => ∫ t in (0:ℝ)..1, c.flux t R) atTop (𝓝 (factor r * primitive b 1)) := by
  rw [primitive,← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => |factor r| * exp (|r| * c.K) * (c.C+c.C))
  · exact Eventually.of_forall fun _ =>
      ((c.flux_cont_of_continuous hb).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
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

theorem cost_limit_of_continuous (hb : Continuous b) :
    Tendsto (fun R => ∫ z in (0:ℝ)..R, c.cost z) atTop (𝓝 (factor r * primitive b 1 - factor r * c.moment)) := by
  have hc : Continuous (c.U 1) := (c.U_cont_of_continuous hb).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (c.U 1) (Ioi (0:ℝ)) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul c.K).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
      c.U_bound ⟨zero_le_one,le_rfl⟩ hy.out.le
  rw [c.moment_eq_of_continuous hb]
  refine ((c.flux_limit_of_continuous hb).sub
    ((intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id).const_mul (factor r))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz using (c.rectangle_balance_of_continuous hb hz).symm

/-- Entropy balance with the two nonnegative losses combined in a single
integrand. The integration in time is performed first. -/
theorem entropy_of_continuous (hb : Continuous b) :
    IntegrableOn c.cost (Ioi (0:ℝ)) ∧
    (∫ z in Ioi (0:ℝ), c.cost z) = factor r * primitive b 1 - factor r * c.moment := by
  have hc := c.cost_cont_of_continuous hb
  have hd : ∀ z ∈ Ici (0:ℝ), HasDerivAt (primitive c.cost) (c.cost z) z :=
    fun z _ => intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun z _ => c.cost_nonneg z) (c.cost_limit_of_continuous hb),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun z _ => c.cost_nonneg z) (c.cost_limit_of_continuous hb)]
  simp [primitive]

/-- The first moment at zero drift recovers the full time integral. -/
theorem moment_at_zero (c : Cell b 0) (hb : Continuous b) :
    c.moment = primitive b 1 := by
  have h := (c.entropy_of_continuous hb).2
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa [cost,loss,density,factor] using h.symm

/-- Strict inequality about the input integral, for either nonzero drift sign. -/
theorem centered_sign (hb : Continuous b) {t : ℝ} (hmem : t ∈ Icc (0:ℝ) 1)
    (ht : b t ≠ 0) (hr : r ≠ 0) : r * (c.moment - primitive b 1) < 0 := by
  have h := intervalIntegral.integral_pos zero_lt_one (c.cost_cont_of_continuous hb).continuousOn
    (fun z _ => c.cost_nonneg z) ⟨0,⟨le_rfl,zero_le_one⟩,c.cost_pos_of_continuous hb hmem ht hr⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  obtain ⟨hi,he⟩ := c.entropy_of_continuous hb
  have hp := h.trans_le (setIntegral_mono_set hi (Eventually.of_forall c.cost_nonneg)
    (Eventually.of_forall (fun _ h => h.1)))
  simp only [he,factor,hr,ite_false,sub_pos] at hp
  rw [mul_sub]
  exact sub_neg.mpr hp

/-- For a compact pulse a nonzero value necessarily lies in the unit interval. -/
theorem moment_centered_sign (hb : Continuous b) (hs : tsupport b ⊆ Ioo 0 1)
    (hne : b ≠ 0) (hr : r ≠ 0) : r * (c.moment - primitive b 1) < 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  exact c.centered_sign hb (Ioo_subset_Icc_self (hs (subset_tsupport b ht))) ht hr

end SingleControl.Pulse.Cell
