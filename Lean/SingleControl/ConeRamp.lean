module
public import SingleControl.ConeHistory

/-! # An explicit ramp between prescribed levels -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

theorem P_left {x : ℝ} (hx : x ≤ 0) : P x = 0 := by
  have h := increment x 0
  rw [P_zero,intervalIntegral.integral_of_le hx,
    setIntegral_eq_zero_of_forall_eq_zero (f := ψ) (t := Ioc x 0) (fun y hy =>
      outside (fun he => (show y ≤ 0 from hy.2).not_gt he.1))] at h
  exact (sub_eq_zero.mp h).symm

theorem P_right {x : ℝ} (hx : 1 ≤ x) : P x = 1 := by
  have h := increment 1 x
  rw [P_one,intervalIntegral.integral_of_le hx,
    setIntegral_eq_zero_of_forall_eq_zero (f := ψ) (t := Ioc 1 x) (fun y hy =>
      outside (fun he => (show 1 < y from hy.1).not_ge he.2.le))] at h
  exact sub_eq_zero.mp h

theorem P_range (x : ℝ) : P x ∈ Icc (0:ℝ) 1 := by
  rcases le_or_gt x 0 with h|h
  · simp [P_left h]
  rcases le_or_gt 1 x with h'|h'
  · simp [P_right h']
  exact (forward ⟨x,h.le,h'.le⟩).property

theorem ψ_bound : ∃ K : ℝ, 0 < K ∧ ∀ x, |ψ x| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) smooth.continuous.continuousOn
  have hK' := (norm_nonneg _).trans (hK 0 (by norm_num))
  refine ⟨K+1,by positivity,?_⟩
  intro x
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hK _ (Ioo_subset_Icc_self h)).trans (le_add_of_nonneg_right zero_le_one)
  · rw [outside h,abs_zero]
    positivity

/-- Smooth change of level h, starting at time a, in duration u. -/
def ramp (a u h s : ℝ) := h/u * ψ ((s-a)/u)

variable {a u h s : ℝ}

theorem ramp_smooth (a u h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ramp a u h) :=
  contDiff_const.mul (smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem ramp_before (hu : 0 < u) (hs : s ≤ a) : ramp a u h s = 0 := by
  have hx : (s-a)/u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hu.le
  rw [ramp,outside (fun h => hx.not_gt h.1),mul_zero]

theorem ramp_after (hu : 0 < u) (hs : a+u ≤ s) : ramp a u h s = 0 := by
  have hx : 1 ≤ (s-a)/u := (le_div_iff₀ hu).mpr (by linarith)
  rw [ramp,outside (fun h => hx.not_gt h.2),mul_zero]

theorem ramp_primitive (ha : 0 ≤ a) (hu : 0 < u) (h s : ℝ) :
    primitive (ramp a u h) s = h * P ((s-a)/u) := by
  have hd (x : ℝ) : HasDerivAt (fun s => h * P ((s-a)/u)) (ramp a u h x) x := by
    convert! ((P_deriv _).comp x (((hasDerivAt_id' x).sub_const a).div_const u)).const_mul h
      using 1
    unfold ramp
    ring
  have hz : (0-a)/u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hu.le
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((ramp_smooth a u h).continuous.intervalIntegrable _ _),P_left hz,mul_zero,sub_zero]

theorem ramp_end (ha : 0 ≤ a) (hu : 0 < u) (hs : a+u ≤ s) (h : ℝ) :
    primitive (ramp a u h) s = h := by
  rw [ramp_primitive ha hu,P_right ((le_div_iff₀ hu).mpr (by linarith)),mul_one]

theorem ramp_between (ha : 0 ≤ a) (hu : 0 < u) (p q s : ℝ) :
    p + primitive (ramp a u (q-p)) s ∈ Set.uIcc p q := by
  rw [ramp_primitive ha hu]
  obtain ⟨hl,hr⟩ := P_range ((s-a)/u)
  rcases le_total p q with h|h
  · rw [uIcc_of_le h]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hl),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr h) hr]⟩
  · rw [uIcc_of_ge h]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)],
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl)⟩

theorem ramp_scale (hu : 0 < u) (a h t : ℝ) :
    ramp a u h (a+u*t) = h/u * ψ t := by
  rw [ramp,add_sub_cancel_left,mul_div_cancel_left₀ _ hu.ne']


theorem primitive_congr {f g : ℝ → ℝ} (ha : 0 ≤ a) (h : ∀ s ∈ Icc (0:ℝ) a, f s = g s) :
    primitive f a = primitive g a := by
  unfold primitive
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  exact fun x hx => h x hx

theorem primitive_flat {f : ℝ → ℝ} (hf : Continuous f) (has : a ≤ s)
    (h : ∀ x ∈ Icc a s, f x = 0) : primitive f s = primitive f a := by
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a s)
  rw [intervalIntegral.integral_of_le has,
    setIntegral_eq_zero_of_forall_eq_zero (f := f) (t := Ioc a s)
      (fun x hx => h x (Ioc_subset_Icc_self hx)),add_zero] at he
  exact he.symm

theorem primitive_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (s : ℝ) :
    primitive (fun x => f x + g x) s = primitive f s + primitive g s :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)


end Transition
end SingleControl.Cone
