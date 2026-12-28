module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports
public import FlowAnalysis.Cutoff

@[expose] public section

/-!
# Actual smooth signed pulses and their clocks

The clock is an explicit rescaling of Mathlib's infinitely differentiable
transition function. Its actual derivative is the pulse. The fundamental theorem
of calculus proves the prescribed signed pulse integral; support and
endpoint plateaus are conclusions of the construction.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.SmoothPulse

noncomputable section

def clock (l r amount t : ℝ) : ℝ :=
  amount * Real.smoothTransition ((t - l) / (r - l))

def pulse (l r amount : ℝ) : ℝ → ℝ := deriv (clock l r amount)

theorem clock_contDiff (l r amount : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (clock l r amount) := by
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (r - l)))

theorem clock_hasDerivAt (l r amount t : ℝ) :
    HasDerivAt (clock l r amount) (pulse l r amount t) t :=
  ((clock_contDiff l r amount).differentiable (by simp) t).hasDerivAt

theorem pulse_contDiff (l r amount : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (pulse l r amount) := by
  exact (contDiff_infty_iff_deriv.mp (clock_contDiff l r amount)).2

theorem clock_eq_zero {l r amount t : ℝ} (hlr : l < r) (ht : t ≤ l) :
    clock l r amount t = 0 := by
  rw [clock, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hlr).le), mul_zero]

theorem clock_eq_amount {l r amount t : ℝ} (hlr : l < r) (ht : r ≤ t) :
    clock l r amount t = amount := by
  have harg : 1 ≤ (t - l) / (r - l) :=
    (le_div_iff₀ (sub_pos.mpr hlr)).mpr (by linarith)
  rw [clock, Real.smoothTransition.one_of_one_le harg, mul_one]

theorem pulse_eq_zero_left {l r amount t : ℝ} (hlr : l < r) (ht : t ≤ l) :
    pulse l r amount t = 0 := by
  have hd : HasDerivWithinAt (clock l r amount) 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_mem
      (fun y hy => clock_eq_zero hlr (hy.trans ht)) (le_refl t)
  exact hd.deriv_eq_zero (uniqueDiffWithinAt_Iic t)

theorem pulse_eq_zero_right {l r amount t : ℝ} (hlr : l < r) (ht : r ≤ t) :
    pulse l r amount t = 0 := by
  have hd : HasDerivWithinAt (clock l r amount) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) amount).congr_of_mem
      (fun y hy => clock_eq_amount hlr (ht.trans hy)) (le_refl t)
  exact hd.deriv_eq_zero (uniqueDiffWithinAt_Ici t)

theorem pulse_support_subset {l r : ℝ} (hlr : l < r) (amount : ℝ) :
    Function.support (pulse l r amount) ⊆ Ioo l r := by
  intro t ht
  constructor
  · by_contra h
    exact ht (pulse_eq_zero_left hlr (le_of_not_gt h))
  · by_contra h
    exact ht (pulse_eq_zero_right hlr (le_of_not_gt h))

theorem pulse_tsupport_subset {l r : ℝ} (hlr : l < r) (amount : ℝ) :
    tsupport (pulse l r amount) ⊆ Icc l r :=
  closure_minimal ((pulse_support_subset hlr amount).trans Ioo_subset_Icc_self) isClosed_Icc

theorem pulse_hasCompactSupport {l r : ℝ} (hlr : l < r) (amount : ℝ) :
    HasCompactSupport (pulse l r amount) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((pulse_support_subset hlr amount).trans Ioo_subset_Icc_self)

theorem pulse_integrable {l r : ℝ} (hlr : l < r) (amount : ℝ) :
    Integrable (pulse l r amount) :=
  (pulse_contDiff l r amount).continuous.integrable_of_hasCompactSupport
    (pulse_hasCompactSupport hlr amount)

/-- The prescribed signed time is obtained from an actual interval integral. -/
theorem pulse_integral {l r : ℝ} (hlr : l < r) (amount : ℝ) :
    (∫ t in l..r, pulse l r amount t) = amount := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => clock_hasDerivAt l r amount t)
    ((pulse_contDiff l r amount).continuous.intervalIntegrable l r),
    clock_eq_amount hlr le_rfl, clock_eq_zero hlr le_rfl, sub_zero]

theorem pulse_integral_outer {a l r b amount : ℝ} (hlr : l < r)
    (hal : a ≤ l) (hrb : r ≤ b) :
    (∫ t in a..b, pulse l r amount t) = amount := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => clock_hasDerivAt l r amount t)
    ((pulse_contDiff l r amount).continuous.intervalIntegrable a b),
    clock_eq_amount hlr hrb, clock_eq_zero hlr hal, sub_zero]

/-- A genuine smooth pulse compactly supported strictly inside any prescribed
nonempty open interval, with any prescribed signed integral. -/
theorem exists_signed_pulse {a b : ℝ} (hab : a < b) (amount : ℝ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Ioo a b ∧ (∫ t in a..b, β t) = amount := by
  let l := (2 * a + b) / 3
  let r := (a + 2 * b) / 3
  have hlr : l < r := by dsimp [l, r]; linarith
  have hal : a < l := by dsimp [l]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  refine ⟨pulse l r amount, pulse_contDiff _ _ _, pulse_hasCompactSupport hlr amount,
    ?_, pulse_integral_outer hlr hal.le hrb.le⟩
  exact (pulse_tsupport_subset hlr amount).trans
    (fun _ ht => ⟨hal.trans_le ht.1, ht.2.trans_lt hrb⟩)

/-- An explicit positive smooth window used to weight visiting intervals. -/
def positiveWindow (a b t : ℝ) : ℝ := Cutoff.theta (t - a) * Cutoff.theta (b - t)

theorem positiveWindow_contDiff (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (positiveWindow a b) :=
  (Cutoff.theta_contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Cutoff.theta_contDiff.comp (contDiff_const.sub contDiff_id))

theorem positiveWindow_nonneg (a b t : ℝ) : 0 ≤ positiveWindow a b t :=
  mul_nonneg (Cutoff.theta_nonneg _) (Cutoff.theta_nonneg _)

theorem positiveWindow_pos {a b t : ℝ} (ht : t ∈ Ioo a b) :
    0 < positiveWindow a b t :=
  mul_pos (Cutoff.theta_pos (sub_pos.mpr ht.1)) (Cutoff.theta_pos (sub_pos.mpr ht.2))

theorem positiveWindow_eq_zero {a b t : ℝ} (ht : t ≤ a ∨ b ≤ t) :
    positiveWindow a b t = 0 := by
  rcases ht with ht | ht
  · simp [positiveWindow, Cutoff.theta_zero (sub_nonpos.mpr ht)]
  · simp [positiveWindow, Cutoff.theta_zero (sub_nonpos.mpr ht)]

theorem positiveWindow_tsupport_subset (a b : ℝ) :
    tsupport (positiveWindow a b) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra h
    exact ht (positiveWindow_eq_zero (Or.inl (le_of_lt (lt_of_not_ge h))))
  · by_contra h
    exact ht (positiveWindow_eq_zero (Or.inr (le_of_lt (lt_of_not_ge h))))

theorem positiveWindow_hasCompactSupport (a b : ℝ) :
    HasCompactSupport (positiveWindow a b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (positiveWindow_tsupport_subset a b)

end
end FlowAnalysis.SmoothPulse
