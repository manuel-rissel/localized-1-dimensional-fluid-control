module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothPulse

@[expose] public section

/-!
# Explicit smooth clocks for the vortex return and injection schedule

The outbound pulse lies in (1/8,1/4), its time-reflected inbound pulse lies
in (3/4,7/8), and the injection pulse lies in (3/8,5/8). All clocks are
actual rescalings of the smooth transition function. Derivatives, plateaus,
compact pulse supports, the antisymmetric return velocity, and the overlap
identities used by the injected transport field are proved on the real line.
-/

noncomputable section

namespace FlowAnalysis.ReturnClock

open Set MeasureTheory
open scoped Topology

def outboundClock : ℝ → ℝ := SmoothPulse.clock (1 / 8) (1 / 4) 1
def outboundPulse : ℝ → ℝ := SmoothPulse.pulse (1 / 8) (1 / 4) 1
def inboundClock (t : ℝ) : ℝ := 1 - outboundClock (1 - t)
def inboundPulse (t : ℝ) : ℝ := outboundPulse (1 - t)
def returnPulse (t : ℝ) : ℝ := -outboundPulse t + inboundPulse t
def returnClock (t : ℝ) : ℝ := -outboundClock t + inboundClock t
def injectionClock : ℝ → ℝ := SmoothPulse.clock (3 / 8) (5 / 8) 1
def injectionPulse : ℝ → ℝ := SmoothPulse.pulse (3 / 8) (5 / 8) 1

theorem outboundClock_contDiff : ContDiff ℝ (⊤ : ℕ∞) outboundClock :=
  SmoothPulse.clock_contDiff _ _ _

theorem outboundPulse_contDiff : ContDiff ℝ (⊤ : ℕ∞) outboundPulse :=
  SmoothPulse.pulse_contDiff _ _ _

theorem inboundClock_contDiff : ContDiff ℝ (⊤ : ℕ∞) inboundClock :=
  contDiff_const.sub (outboundClock_contDiff.comp (contDiff_const.sub contDiff_id))

theorem inboundPulse_contDiff : ContDiff ℝ (⊤ : ℕ∞) inboundPulse :=
  outboundPulse_contDiff.comp (contDiff_const.sub contDiff_id)

theorem returnPulse_contDiff : ContDiff ℝ (⊤ : ℕ∞) returnPulse :=
  outboundPulse_contDiff.neg.add inboundPulse_contDiff

theorem returnClock_contDiff : ContDiff ℝ (⊤ : ℕ∞) returnClock :=
  outboundClock_contDiff.neg.add inboundClock_contDiff

theorem injectionClock_contDiff : ContDiff ℝ (⊤ : ℕ∞) injectionClock :=
  SmoothPulse.clock_contDiff _ _ _

theorem injectionPulse_contDiff : ContDiff ℝ (⊤ : ℕ∞) injectionPulse :=
  SmoothPulse.pulse_contDiff _ _ _

theorem outboundClock_hasDerivAt (t : ℝ) :
    HasDerivAt outboundClock (outboundPulse t) t :=
  SmoothPulse.clock_hasDerivAt _ _ _ _

theorem inboundClock_hasDerivAt (t : ℝ) :
    HasDerivAt inboundClock (inboundPulse t) t := by
  change HasDerivAt (fun s => 1 - outboundClock (1 - s)) (inboundPulse t) t
  simpa only [inboundPulse, Function.comp_def, mul_neg_one, neg_neg] using
    (((outboundClock_hasDerivAt (1 - t)).comp t
      ((hasDerivAt_id t).const_sub 1)).const_sub 1)

theorem returnClock_hasDerivAt (t : ℝ) :
    HasDerivAt returnClock (returnPulse t) t :=
  (outboundClock_hasDerivAt t).neg.add (inboundClock_hasDerivAt t)

theorem injectionClock_hasDerivAt (t : ℝ) :
    HasDerivAt injectionClock (injectionPulse t) t :=
  SmoothPulse.clock_hasDerivAt _ _ _ _

theorem outboundClock_eq_zero {t : ℝ} (ht : t ≤ 1 / 8) : outboundClock t = 0 :=
  SmoothPulse.clock_eq_zero (by norm_num) ht

theorem outboundClock_eq_one {t : ℝ} (ht : 1 / 4 ≤ t) : outboundClock t = 1 :=
  SmoothPulse.clock_eq_amount (by norm_num) ht

theorem inboundClock_eq_zero {t : ℝ} (ht : t ≤ 3 / 4) : inboundClock t = 0 := by
  rw [inboundClock, outboundClock_eq_one (by linarith)]
  norm_num

theorem inboundClock_eq_one {t : ℝ} (ht : 7 / 8 ≤ t) : inboundClock t = 1 := by
  rw [inboundClock, outboundClock_eq_zero (by linarith)]
  norm_num

theorem injectionClock_eq_zero {t : ℝ} (ht : t ≤ 3 / 8) : injectionClock t = 0 :=
  SmoothPulse.clock_eq_zero (by norm_num) ht

theorem injectionClock_eq_one {t : ℝ} (ht : 5 / 8 ≤ t) : injectionClock t = 1 :=
  SmoothPulse.clock_eq_amount (by norm_num) ht

theorem outboundClock_mem_Icc (t : ℝ) : outboundClock t ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ 1 * Real.smoothTransition _ ∧ 1 * Real.smoothTransition _ ≤ 1
  simpa only [one_mul] using
    And.intro (Real.smoothTransition.nonneg ((t - 1 / 8) / (1 / 4 - 1 / 8)))
      (Real.smoothTransition.le_one ((t - 1 / 8) / (1 / 4 - 1 / 8)))

theorem inboundClock_mem_Icc (t : ℝ) : inboundClock t ∈ Icc (0 : ℝ) 1 := by
  have h := outboundClock_mem_Icc (1 - t)
  change 0 ≤ 1 - outboundClock (1 - t) ∧ 1 - outboundClock (1 - t) ≤ 1
  constructor <;> linarith [h.1, h.2]

theorem injectionClock_mem_Icc (t : ℝ) : injectionClock t ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ 1 * Real.smoothTransition _ ∧ 1 * Real.smoothTransition _ ≤ 1
  simpa only [one_mul] using
    And.intro (Real.smoothTransition.nonneg ((t - 3 / 8) / (5 / 8 - 3 / 8)))
      (Real.smoothTransition.le_one ((t - 3 / 8) / (5 / 8 - 3 / 8)))

@[simp] theorem outboundClock_zero : outboundClock 0 = 0 := outboundClock_eq_zero (by norm_num)
@[simp] theorem outboundClock_one : outboundClock 1 = 1 := outboundClock_eq_one (by norm_num)
@[simp] theorem inboundClock_zero : inboundClock 0 = 0 := inboundClock_eq_zero (by norm_num)
@[simp] theorem inboundClock_one : inboundClock 1 = 1 := inboundClock_eq_one (by norm_num)
@[simp] theorem injectionClock_zero : injectionClock 0 = 0 := injectionClock_eq_zero (by norm_num)
@[simp] theorem injectionClock_one : injectionClock 1 = 1 := injectionClock_eq_one (by norm_num)

theorem outboundPulse_eq_zero_left {t : ℝ} (ht : t ≤ 1 / 8) : outboundPulse t = 0 :=
  SmoothPulse.pulse_eq_zero_left (by norm_num) ht

theorem outboundPulse_eq_zero_right {t : ℝ} (ht : 1 / 4 ≤ t) : outboundPulse t = 0 :=
  SmoothPulse.pulse_eq_zero_right (by norm_num) ht

theorem inboundPulse_eq_zero_left {t : ℝ} (ht : t ≤ 3 / 4) : inboundPulse t = 0 :=
  outboundPulse_eq_zero_right (by linarith)

theorem inboundPulse_eq_zero_right {t : ℝ} (ht : 7 / 8 ≤ t) : inboundPulse t = 0 :=
  outboundPulse_eq_zero_left (by linarith)

theorem injectionPulse_eq_zero_left {t : ℝ} (ht : t ≤ 3 / 8) : injectionPulse t = 0 :=
  SmoothPulse.pulse_eq_zero_left (by norm_num) ht

theorem injectionPulse_eq_zero_right {t : ℝ} (ht : 5 / 8 ≤ t) : injectionPulse t = 0 :=
  SmoothPulse.pulse_eq_zero_right (by norm_num) ht

theorem outboundPulse_support_subset : Function.support outboundPulse ⊆ Ioo (1 / 8) (1 / 4) :=
  SmoothPulse.pulse_support_subset (by norm_num) 1

theorem inboundPulse_support_subset : Function.support inboundPulse ⊆ Ioo (3 / 4) (7 / 8) := by
  intro t ht
  have h := outboundPulse_support_subset (show outboundPulse (1 - t) ≠ 0 from ht)
  constructor <;> linarith [h.1, h.2]

theorem injectionPulse_support_subset : Function.support injectionPulse ⊆ Ioo (3 / 8) (5 / 8) :=
  SmoothPulse.pulse_support_subset (by norm_num) 1

theorem outboundPulse_tsupport_subset : tsupport outboundPulse ⊆ Icc (1 / 8) (1 / 4) :=
  SmoothPulse.pulse_tsupport_subset (by norm_num) 1

theorem inboundPulse_tsupport_subset : tsupport inboundPulse ⊆ Icc (3 / 4) (7 / 8) :=
  closure_minimal (inboundPulse_support_subset.trans Ioo_subset_Icc_self) isClosed_Icc

theorem injectionPulse_tsupport_subset : tsupport injectionPulse ⊆ Icc (3 / 8) (5 / 8) :=
  SmoothPulse.pulse_tsupport_subset (by norm_num) 1

theorem outboundPulse_hasCompactSupport : HasCompactSupport outboundPulse :=
  SmoothPulse.pulse_hasCompactSupport (by norm_num) 1

theorem inboundPulse_hasCompactSupport : HasCompactSupport inboundPulse :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (inboundPulse_support_subset.trans Ioo_subset_Icc_self)

theorem injectionPulse_hasCompactSupport : HasCompactSupport injectionPulse :=
  SmoothPulse.pulse_hasCompactSupport (by norm_num) 1

theorem returnPulse_eq_zero_left {t : ℝ} (ht : t ≤ 1 / 8) : returnPulse t = 0 := by
  rw [returnPulse, outboundPulse_eq_zero_left ht, inboundPulse_eq_zero_left (by linarith)]
  norm_num

theorem returnPulse_eq_zero_right {t : ℝ} (ht : 7 / 8 ≤ t) : returnPulse t = 0 := by
  rw [returnPulse, outboundPulse_eq_zero_right (by linarith), inboundPulse_eq_zero_right ht]
  norm_num

theorem returnPulse_tsupport_subset : tsupport returnPulse ⊆ Icc (1 / 8) (7 / 8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra h
    exact ht (returnPulse_eq_zero_left (le_of_not_ge h))
  · by_contra h
    exact ht (returnPulse_eq_zero_right (le_of_not_ge h))

theorem returnPulse_hasCompactSupport : HasCompactSupport returnPulse :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) returnPulse_tsupport_subset

/-- The velocity profile is exactly antisymmetric about the midpoint. -/
theorem returnPulse_reflect (t : ℝ) : returnPulse (1 - t) = -returnPulse t := by
  simp only [returnPulse, inboundPulse, show 1 - (1 - t) = t by ring]
  ring

/-- Injection has not begun on the outbound pulse's support. -/
theorem injectionClock_mul_outboundPulse (t : ℝ) :
    injectionClock t * outboundPulse t = 0 := by
  by_cases ht : t ≤ 3 / 8
  · rw [injectionClock_eq_zero ht, zero_mul]
  · rw [outboundPulse_eq_zero_right (by linarith), mul_zero]

/-- The transport coefficient seen after injection is exactly the derivative
of the inbound displacement clock. -/
theorem injectionClock_mul_returnPulse (t : ℝ) :
    injectionClock t * returnPulse t = injectionClock t * inboundPulse t := by
  rw [returnPulse, mul_add, mul_neg, injectionClock_mul_outboundPulse, neg_zero, zero_add]

/-- Whenever injection occurs, the inbound displacement is still zero. -/
theorem injectionPulse_eq_zero_or_inboundClock_eq_zero (t : ℝ) :
    injectionPulse t = 0 ∨ inboundClock t = 0 := by
  by_cases ht : injectionPulse t = 0
  · exact Or.inl ht
  · have hs := injectionPulse_support_subset ht
    exact Or.inr (inboundClock_eq_zero (by linarith [hs.2]))

theorem returnClock_eq_zero_left {t : ℝ} (ht : t ≤ 1 / 8) : returnClock t = 0 := by
  rw [returnClock, outboundClock_eq_zero ht, inboundClock_eq_zero (by linarith)]
  norm_num

theorem returnClock_eq_zero_right {t : ℝ} (ht : 7 / 8 ≤ t) : returnClock t = 0 := by
  rw [returnClock, outboundClock_eq_one (by linarith), inboundClock_eq_one ht]
  norm_num

@[simp] theorem returnClock_zero : returnClock 0 = 0 := returnClock_eq_zero_left (by norm_num)
@[simp] theorem returnClock_one : returnClock 1 = 0 := returnClock_eq_zero_right (by norm_num)

theorem returnPulse_integral : (∫ t in (0 : ℝ)..1, returnPulse t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => returnClock_hasDerivAt t)
    (returnPulse_contDiff.continuous.intervalIntegrable 0 1), returnClock_one, returnClock_zero]
  norm_num

theorem injectionPulse_integral : (∫ t in (0 : ℝ)..1, injectionPulse t) = 1 :=
  SmoothPulse.pulse_integral_outer (by norm_num) (by norm_num) (by norm_num)

end FlowAnalysis.ReturnClock
