module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothPulse
public import FlowAnalysis.FlowAccessibility
public import FlowAnalysis.VisitingWeight

@[expose] public section

/-!
# Smooth realization of finite flow words

Every signed letter receives its own explicit smooth clock. All the clocked
flow factors are composed for every time, so smoothness follows by ordinary
composition and no unproved piecewise gluing is used. The clocks have disjoint
active windows. Prefix plateaus realize the idle visits, and inverse words
produce an exact returning endpoint.

Existence and regularity of the autonomous complete flows are explicit ODE
inputs. The schedule, scalar controls, their supports, idle intervals and
resulting time-dependent ODE are proved from those inputs.
-/

open Set Filter
open scoped Topology Manifold Interval

namespace FlowAnalysis.SmoothFlowWords

noncomputable section

abbrev Letter (I : Type*) := VisitingLoops.Letter (I × ℝ)

def letterAmount {I : Type*} (a : Letter I) : ℝ := if a.2 then a.1.2 else -a.1.2

def letterClock {I : Type*} (a : Letter I) (k t : ℝ) : ℝ :=
  SmoothPulse.clock (3 * k + 1) (3 * k + 2) (letterAmount a) t

def letterCoefficient {I : Type*} (a : Letter I) (k t : ℝ) : ℝ :=
  SmoothPulse.pulse (3 * k + 1) (3 * k + 2) (letterAmount a) t

theorem letterClock_contDiff {I : Type*} (a : Letter I) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (letterClock a k) := SmoothPulse.clock_contDiff _ _ _

theorem letterCoefficient_contDiff {I : Type*} (a : Letter I) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (letterCoefficient a k) := SmoothPulse.pulse_contDiff _ _ _

theorem letterClock_hasDerivAt {I : Type*} (a : Letter I) (k t : ℝ) :
    HasDerivAt (letterClock a k) (letterCoefficient a k t) t :=
  SmoothPulse.clock_hasDerivAt _ _ _ _

theorem letterClock_zero {I : Type*} (a : Letter I) (k t : ℝ) (ht : t ≤ 3 * k + 1) :
    letterClock a k t = 0 := SmoothPulse.clock_eq_zero (by linarith) ht

theorem letterClock_final {I : Type*} (a : Letter I) (k t : ℝ) (ht : 3 * k + 2 ≤ t) :
    letterClock a k t = letterAmount a := SmoothPulse.clock_eq_amount (by linarith) ht

theorem letterCoefficient_zero_left {I : Type*} (a : Letter I) (k t : ℝ)
    (ht : t ≤ 3 * k + 1) : letterCoefficient a k t = 0 :=
  SmoothPulse.pulse_eq_zero_left (by linarith) ht

theorem letterCoefficient_zero_right {I : Type*} (a : Letter I) (k t : ℝ)
    (ht : 3 * k + 2 ≤ t) : letterCoefficient a k t = 0 :=
  SmoothPulse.pulse_eq_zero_right (by linarith) ht

section TopologicalWords

variable {X I : Type*} [TopologicalSpace X]

/-- The clocked factors are composed in chronological order for every time. -/
def scheduledHomeomorph (flow : I → ℝ → X ≃ₜ X) : List (Letter I) → ℝ → ℝ → X ≃ₜ X
  | [], _, _ => Homeomorph.refl X
  | a :: w, k, t => (flow a.1.1 (letterClock a k t)).trans
      (scheduledHomeomorph flow w (k + 1) t)

@[simp] theorem scheduled_nil (flow : I → ℝ → X ≃ₜ X) (k t : ℝ) :
    scheduledHomeomorph flow [] k t = Homeomorph.refl X := rfl

@[simp] theorem scheduled_cons_apply (flow : I → ℝ → X ≃ₜ X)
    (a : Letter I) (w : List (Letter I)) (k t : ℝ) (x : X) :
    scheduledHomeomorph flow (a :: w) k t x =
      scheduledHomeomorph flow w (k + 1) t (flow a.1.1 (letterClock a k t) x) := rfl

theorem flow_letterAmount (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x)) (a : Letter I) :
    flow a.1.1 (letterAmount a) =
      VisitingLoops.letterHomeomorph (FlowAccessibility.flowGenerators flow) a := by
  rcases a with ⟨⟨i, t⟩, b⟩
  cases b
  · exact FlowAccessibility.flow_neg_eq_inverse flow hzero hadd i t
  · rfl

theorem scheduled_before (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (w : List (Letter I)) (k t : ℝ) (ht : t ≤ 3 * k + 1) :
    scheduledHomeomorph flow w k t = Homeomorph.refl X := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    ext x
    rw [scheduled_cons_apply, letterClock_zero a k t ht, hzero,
      ih (k + 1) (by linarith)]
    rfl

theorem scheduled_after (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (w : List (Letter I)) (k t : ℝ) (ht : 3 * (k + w.length) ≤ t) :
    scheduledHomeomorph flow w k t =
      VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    ext x
    rw [scheduled_cons_apply, letterClock_final a k t (by linarith),
      flow_letterAmount flow hzero hadd,
      ih (k + 1) (by linarith), VisitingLoops.wordHomeomorph_cons_apply]

/-- A split word has the expected factorization, with the later clocks shifted
by exactly the number of earlier letters. -/
theorem scheduled_append (flow : I → ℝ → X ≃ₜ X)
    (v w : List (Letter I)) (k t : ℝ) :
    scheduledHomeomorph flow (v ++ w) k t =
      (scheduledHomeomorph flow v k t).trans
        (scheduledHomeomorph flow w (k + v.length) t) := by
  induction v generalizing k with
  | nil => ext x; simp
  | cons a v ih =>
    ext x
    simp only [List.cons_append, scheduled_cons_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih, Homeomorph.trans_apply]
    congr 2
    ring

/-- The open gap after every pref is an actual idle visiting interval. -/
theorem scheduled_prefix_plateau (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (v w : List (Letter I)) (k t : ℝ)
    (ht : t ∈ Icc (3 * (k + v.length)) (3 * (k + v.length) + 1)) :
    scheduledHomeomorph flow (v ++ w) k t =
      VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) v := by
  rw [scheduled_append, scheduled_after flow hzero hadd v k t ht.1,
    scheduled_before flow hzero w (k + v.length) t ht.2]
  ext x
  rfl

theorem continuous_scheduled (flow : I → ℝ → X ≃ₜ X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (w : List (Letter I)) (k : ℝ) :
    Continuous (fun p : ℝ × X => scheduledHomeomorph flow w k p.1 p.2) := by
  induction w generalizing k with
  | nil => exact continuous_snd
  | cons a w ih =>
    exact (ih (k + 1)).comp (continuous_fst.prodMk
      ((hflow a.1.1).comp (((letterClock_contDiff a k).continuous.comp continuous_fst).prodMk
        continuous_snd)))

end TopologicalWords

section SmoothWords

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness is proved by finite composition of the globally defined clocked
flow maps; no piecewise differentiability or gluing hypothesis is needed. -/
theorem contDiff_scheduled (flow : I → ℝ → E ≃ₜ E)
    (hflow : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow i p.1 p.2))
    (w : List (Letter I)) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => scheduledHomeomorph flow w k p.1 p.2) := by
  induction w generalizing k with
  | nil => exact contDiff_snd
  | cons a w ih =>
    exact (ih (k + 1)).comp (contDiff_fst.prodMk
      ((hflow a.1.1).comp (((letterClock_contDiff a k).comp contDiff_fst).prodMk contDiff_snd)))

/-- The finite-dimensional time-dependent vector field of the schedule. -/
def wordVelocity {X : Type*} (Z : I → X → E) : List (Letter I) → ℝ → ℝ → X → E
  | [], _, _, _ => 0
  | a :: w, k, t, x => letterCoefficient a k t • Z a.1.1 x + wordVelocity Z w (k + 1) t x

theorem wordVelocity_zero_before {X : Type*} (Z : I → X → E) (w : List (Letter I))
    (k t : ℝ) (ht : t ≤ 3 * k + 1) (x : X) : wordVelocity Z w k t x = 0 := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [wordVelocity, letterCoefficient_zero_left a k t ht, zero_smul,
      ih (k + 1) (by linarith), add_zero]

theorem wordVelocity_zero_after {X : Type*} (Z : I → X → E) (w : List (Letter I))
    (k t : ℝ) (ht : 3 * (k + w.length) ≤ t) (x : X) : wordVelocity Z w k t x = 0 := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    simp only [wordVelocity, letterCoefficient_zero_right a k t (by linarith), zero_smul,
      ih (k + 1) (by linarith), add_zero]

/-- The non-overlapping clocks yield exactly the finite linear combination
of the original autonomous fields. The trajectory is the explicit composed
flow; the time-dependent ODE is proved from the autonomous ODE input. -/
theorem scheduled_hasDerivAt (flow : I → ℝ → E ≃ₜ E) (Z : I → E → E)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl E)
    (hODE : ∀ i s x, HasDerivAt (fun r => flow i r x) (Z i (flow i s x)) s)
    (w : List (Letter I)) (k t : ℝ) (x : E) :
    HasDerivAt (fun s => scheduledHomeomorph flow w k s x)
      (wordVelocity Z w k t (scheduledHomeomorph flow w k t x)) t := by
  induction w generalizing k x with
  | nil => exact hasDerivAt_const t x
  | cons a w ih =>
    by_cases ht : t < 3 * k + 3
    · have heq : (fun s => scheduledHomeomorph flow (a :: w) k s x) =ᶠ[𝓝 t]
          (fun s => flow a.1.1 (letterClock a k s) x) := by
        filter_upwards [Iio_mem_nhds (show t < 3 * (k + 1) + 1 by linarith)] with s hs
        rw [scheduled_cons_apply, scheduled_before flow hzero w (k + 1) s (le_of_lt hs)]
        rfl
      have hv : wordVelocity Z (a :: w) k t (scheduledHomeomorph flow (a :: w) k t x) =
          letterCoefficient a k t • Z a.1.1 (flow a.1.1 (letterClock a k t) x) := by
        rw [wordVelocity, wordVelocity_zero_before Z w (k + 1) t (by linarith), add_zero,
          heq.eq_of_nhds]
      rw [hv]
      exact ((hODE a.1.1 (letterClock a k t) x).scomp t
        (letterClock_hasDerivAt a k t)).congr_of_eventuallyEq heq
    · have ht' : 3 * k + 3 ≤ t := le_of_not_gt ht
      have heq : (fun s => scheduledHomeomorph flow (a :: w) k s x) =ᶠ[𝓝 t]
          (fun s => scheduledHomeomorph flow w (k + 1) s (flow a.1.1 (letterAmount a) x)) := by
        filter_upwards [Ioi_mem_nhds (show 3 * k + 2 < t by linarith)] with s hs
        rw [scheduled_cons_apply, letterClock_final a k s (le_of_lt hs)]
      have hv : wordVelocity Z (a :: w) k t (scheduledHomeomorph flow (a :: w) k t x) =
          wordVelocity Z w (k + 1) t
            (scheduledHomeomorph flow w (k + 1) t (flow a.1.1 (letterAmount a) x)) := by
        rw [wordVelocity, letterCoefficient_zero_right a k t (by linarith), zero_smul,
          zero_add, heq.eq_of_nhds]
      rw [hv]
      exact (ih (k + 1) (flow a.1.1 (letterAmount a) x)).congr_of_eventuallyEq heq

end SmoothWords

section UnitInterval

variable {X I : Type*} [TopologicalSpace X]

def duration (w : List (Letter I)) : ℝ := 3 * w.length + 2

theorem duration_pos (w : List (Letter I)) : 0 < duration w := by
  dsimp [duration]
  positivity

/-- An individual scalar coefficient after rescaling the whole word to unit
time. Its integral is still the signed autonomous flow time. -/
def unitLetterCoefficient (w : List (Letter I)) (a : Letter I) (k t : ℝ) : ℝ :=
  duration w * letterCoefficient a k (duration w * t)

theorem unitLetterCoefficient_contDiff (w : List (Letter I)) (a : Letter I) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitLetterCoefficient w a k) := by
  exact contDiff_const.mul ((letterCoefficient_contDiff a k).comp
    (contDiff_const.mul contDiff_id))

theorem unitLetterCoefficient_integral (w : List (Letter I)) (a : Letter I)
    (k : ℕ) (hk : k < w.length) :
    (∫ t in (0 : ℝ)..1, unitLetterCoefficient w a k t) = letterAmount a := by
  have hk' : (k : ℝ) < w.length := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hD : ∀ t : ℝ, HasDerivAt (fun s => letterClock a k (duration w * s))
      (unitLetterCoefficient w a k t) t := by
    intro t
    simpa [unitLetterCoefficient, Function.comp_def, mul_comm] using
      (letterClock_hasDerivAt a k (duration w * t)).comp t
        ((hasDerivAt_id t).const_mul (duration w))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((unitLetterCoefficient_contDiff w a k).continuous.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero]
  rw [letterClock_final a k (duration w) (by dsimp [duration]; linarith),
    letterClock_zero a k 0 (by linarith), sub_zero]

/-- The explicit schedule rescaled to the prescribed unit time interval. -/
def unitTrajectory (flow : I → ℝ → X ≃ₜ X) (w : List (Letter I)) (t : ℝ) (x : X) : X :=
  scheduledHomeomorph flow w 0 (duration w * t) x

theorem unitTrajectory_initial (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X) (w : List (Letter I)) (x : X) :
    unitTrajectory flow w 0 x = x := by
  unfold unitTrajectory
  rw [mul_zero, scheduled_before flow hzero w 0 0 (by norm_num)]
  rfl

theorem unitTrajectory_final (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (w : List (Letter I)) (x : X) :
    unitTrajectory flow w 1 x =
      VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) w x := by
  unfold unitTrajectory
  rw [mul_one, scheduled_after flow hzero hadd w 0 (duration w) (by dsimp [duration]; linarith)]

theorem unitTrajectory_continuous (flow : I → ℝ → X ≃ₜ X)
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2)) (w : List (Letter I)) :
    Continuous (fun p : ℝ × X => unitTrajectory flow w p.1 p.2) := by
  exact (continuous_scheduled flow hflow w 0).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

/-- A finite return schedule has exactly identity terminal map. -/
theorem unitTrajectory_return_final (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (words : List (List (Letter I))) (x : X) :
    unitTrajectory flow (VisitingLoops.concatenateLoops words) 1 x = x := by
  rw [unitTrajectory_final flow hzero hadd, VisitingLoops.concatenateLoops_homeomorph]
  rfl

/-- The chosen unit-time point lies strictly in the idle gap of a prefix. -/
def visitTime (whole pref : List (Letter I)) : ℝ :=
  (3 * pref.length + 1 / 2) / duration whole

theorem visitTime_mem_Ioo {whole pref suffix : List (Letter I)}
    (hsplit : whole = pref ++ suffix) : visitTime whole pref ∈ Ioo (0 : ℝ) 1 := by
  have hd := duration_pos whole
  have hle : (pref.length : ℝ) ≤ whole.length := by
    rw [hsplit, List.length_append, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  constructor
  · dsimp [visitTime]
    exact div_pos (by positivity) hd
  · rw [visitTime, div_lt_one hd]
    dsimp [duration]
    linarith

theorem unitTrajectory_prefix_visit (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (pref suffix : List (Letter I)) (x : X) :
    unitTrajectory flow (pref ++ suffix) (visitTime (pref ++ suffix) pref) x =
      VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) pref x := by
  have hd := ne_of_gt (duration_pos (pref ++ suffix))
  unfold unitTrajectory visitTime
  rw [mul_div_cancel₀ _ hd]
  rw [scheduled_prefix_plateau flow hzero hadd pref suffix 0
    (3 * pref.length + 1 / 2) (by constructor <;> linarith)]

/-- The temporal cutoff is itself explicit, smooth, and compactly supported
strictly inside the unit interval. It is positive at every selected visit. -/
def visitingWindow (w : List (Letter I)) : ℝ → ℝ :=
  SmoothPulse.positiveWindow ((1 / 4) / duration w) ((3 * w.length + 1) / duration w)

theorem visitingWindow_contDiff (w : List (Letter I)) :
    ContDiff ℝ (⊤ : ℕ∞) (visitingWindow w) := SmoothPulse.positiveWindow_contDiff _ _

theorem visitingWindow_nonneg (w : List (Letter I)) (t : ℝ) :
    0 ≤ visitingWindow w t := SmoothPulse.positiveWindow_nonneg _ _ _

theorem visitingWindow_hasCompactSupport (w : List (Letter I)) :
    HasCompactSupport (visitingWindow w) := SmoothPulse.positiveWindow_hasCompactSupport _ _

theorem visitingWindow_tsupport_subset (w : List (Letter I)) :
    tsupport (visitingWindow w) ⊆ Ioo (0 : ℝ) 1 := by
  have hd := duration_pos w
  have ha : 0 < (1 / 4 : ℝ) / duration w := div_pos (by norm_num) hd
  have hb : (3 * w.length + 1 : ℝ) / duration w < 1 := by
    rw [div_lt_one hd]
    dsimp [duration]
    linarith
  exact (SmoothPulse.positiveWindow_tsupport_subset _ _).trans
    (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)

theorem visitingWindow_pos_at_visit {whole pref suffix : List (Letter I)}
    (hsplit : whole = pref ++ suffix) :
    0 < visitingWindow whole (visitTime whole pref) := by
  have hd := duration_pos whole
  have hle : (pref.length : ℝ) ≤ whole.length := by
    rw [hsplit, List.length_append, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply SmoothPulse.positiveWindow_pos
  constructor
  · exact (div_lt_div_iff_of_pos_right hd).mpr (by have := Nat.cast_nonneg (α := ℝ) pref.length; linarith)
  · exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)

/-- Each finite prefix is held fixed throughout an explicitly positive-length
closed interval strictly inside the prescribed unit time interval. -/
theorem unitTrajectory_prefix_idle (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (pref suffix : List (Letter I)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ t ∈ Icc a b, ∀ x,
        unitTrajectory flow (pref ++ suffix) t x =
          VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) pref x) ∧
      (∀ t ∈ Icc a b, 0 < visitingWindow (pref ++ suffix) t) := by
  let d := duration (pref ++ suffix)
  have hd : 0 < d := duration_pos _
  have hn : 0 ≤ (pref.length : ℝ) := Nat.cast_nonneg _
  have hle : (pref.length : ℝ) ≤ (pref ++ suffix).length := by
    simp only [List.length_append, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨(3 * pref.length + 1 / 3) / d, (3 * pref.length + 2 / 3) / d,
    div_pos (by linarith) hd, (div_lt_div_iff_of_pos_right hd).mpr (by linarith), ?_, ?_, ?_⟩
  · rw [div_lt_one hd]
    dsimp [d, duration]
    simp only [List.length_append, Nat.cast_add] at hle ⊢
    linarith
  · intro t ht x
    have hleft := (div_le_iff₀ hd).mp ht.1
    have hright := (le_div_iff₀ hd).mp ht.2
    unfold unitTrajectory
    rw [scheduled_prefix_plateau flow hzero hadd pref suffix 0
      (duration (pref ++ suffix) * t) (by
        change 3 * (0 + (pref.length : ℝ)) ≤ d * t ∧
          d * t ≤ 3 * (0 + (pref.length : ℝ)) + 1
        constructor <;> nlinarith)]

  · intro t ht
    have hleft := (div_le_iff₀ hd).mp ht.1
    have hright := (le_div_iff₀ hd).mp ht.2
    apply SmoothPulse.positiveWindow_pos
    constructor
    · apply (div_lt_iff₀ hd).mpr
      nlinarith
    · apply (lt_div_iff₀ hd).mpr
      nlinarith

theorem concatenateLoops_split (before after : List (List (Letter I))) (w : List (Letter I)) :
    VisitingLoops.concatenateLoops (before ++ w :: after) =
      (VisitingLoops.concatenateLoops before ++ w) ++
        (VisitingLoops.inverseWord w ++ VisitingLoops.concatenateLoops after) := by
  simp [VisitingLoops.concatenateLoops, VisitingLoops.returnLoop, List.append_assoc]

/-- Every selected word occurs on an actual positive idle window of the
constructed return schedule. Earlier loops have exactly restored labels. -/
theorem return_schedule_visits_word (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (words : List (List (Letter I))) (w : List (Letter I)) (hw : w ∈ words) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      0 < visitingWindow (VisitingLoops.concatenateLoops words) t ∧
      ∀ x, unitTrajectory flow (VisitingLoops.concatenateLoops words) t x =
        VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) w x := by
  obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp hw
  let pref := VisitingLoops.concatenateLoops before ++ w
  let suffix := VisitingLoops.inverseWord w ++ VisitingLoops.concatenateLoops after
  have hwhole : VisitingLoops.concatenateLoops words = pref ++ suffix := by
    rw [hsplit, concatenateLoops_split]
  refine ⟨visitTime (VisitingLoops.concatenateLoops words) pref,
    visitTime_mem_Ioo hwhole, visitingWindow_pos_at_visit hwhole, ?_⟩
  intro x
  rw [hwhole, unitTrajectory_prefix_visit flow hzero hadd]
  exact VisitingLoops.visit_after_loops (FlowAccessibility.flowGenerators flow) before w x

/-- This supplies the positive-length idle intervals and cutoff positivity
required by the weight construction in `VisitingWeight`. -/
theorem return_schedule_idle_word (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (words : List (List (Letter I))) (w : List (Letter I)) (hw : w ∈ words) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ t ∈ Icc a b, ∀ x,
        unitTrajectory flow (VisitingLoops.concatenateLoops words) t x =
          VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) w x) ∧
      (∀ t ∈ Icc a b, 0 < visitingWindow (VisitingLoops.concatenateLoops words) t) := by
  obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp hw
  let pref := VisitingLoops.concatenateLoops before ++ w
  let suffix := VisitingLoops.inverseWord w ++ VisitingLoops.concatenateLoops after
  have hwhole : VisitingLoops.concatenateLoops words = pref ++ suffix := by
    rw [hsplit, concatenateLoops_split]
  obtain ⟨a, b, ha, hab, hb, hidle, hpositive⟩ :=
    unitTrajectory_prefix_idle flow hzero hadd pref suffix
  refine ⟨a, b, ha, hab, hb, ?_, ?_⟩
  · intro t ht x
    rw [hwhole, hidle t ht x]
    exact VisitingLoops.visit_after_loops (FlowAccessibility.flowGenerators flow) before w x
  · intro t ht
    rw [hwhole]
    exact hpositive t ht

/-- The finite visiting cover gives a positive visiting integral for the
explicit smooth-clock schedule. No idle-realization hypothesis is supplied. -/
theorem return_schedule_uniform_weight [CompactSpace X] [FirstCountableTopology X]
    (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (words : List (List (Letter I))) (O : Set X)
    (hcover : ∀ x, ∃ w ∈ words,
      VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators flow) w x ∈ O)
    (χ : X → ℝ) (hχ : Continuous χ) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hχone : ∀ x ∈ O, χ x = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ VisitingWeight.weight
      (unitTrajectory flow (VisitingLoops.concatenateLoops words))
      (visitingWindow (VisitingLoops.concatenateLoops words)) χ x := by
  apply VisitingWeight.exists_uniform_positive_weight _ _ _
    (unitTrajectory_continuous flow hflow _)
    (visitingWindow_contDiff _).continuous hχ
    (fun t _ => visitingWindow_nonneg _ t) hχnonneg
  intro x
  obtain ⟨w, hw, hx⟩ := hcover x
  obtain ⟨t, ht, hpositive, hvisit⟩ := return_schedule_visits_word flow hzero hadd words w hw
  exact ⟨t, ht, hpositive, by rw [hvisit x]; exact hχone _ hx⟩

/-- Spanning first-order autonomous flow data on a compact connected surface
produce an actual return schedule and a uniformly positive visiting
weight. Neither a finite visiting cover nor a realization of its words is an
input to this theorem. The spatial cutoff is explicit input data. -/
theorem exists_return_schedule_of_spanning_flows [CompactSpace X]
    [PreconnectedSpace X] [FirstCountableTopology X]
    (chart : X → OpenPartialHomeomorph X (ℝ × ℝ))
    (flow : I → ℝ → X ≃ₜ X)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hadd : ∀ i s t x, flow i (s + t) x = flow i s (flow i t x))
    (hflow : ∀ i, Continuous (fun p : ℝ × X => flow i p.1 p.2))
    (hchart : ∀ x, x ∈ (chart x).source) (Z : X → I → ℝ × ℝ)
    (hC1 : ∀ x i, ContDiffAt ℝ 1
      (FlowAccessibility.coordinateFlow (chart x) flow i) (0, chart x x))
    (htime : ∀ x i, HasDerivAt (fun t => chart x (flow i t x)) (Z x i) 0)
    (hspan : ∀ x, Submodule.span ℝ (Set.range (Z x)) = ⊤)
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty)
    (χ : X → ℝ) (hχ : Continuous χ) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hχone : ∀ x ∈ O, χ x = 1) :
    ∃ words : List (List (Letter I)), ∃ δ : ℝ, 0 < δ ∧
      (∀ x, unitTrajectory flow (VisitingLoops.concatenateLoops words) 0 x = x) ∧
      (∀ x, unitTrajectory flow (VisitingLoops.concatenateLoops words) 1 x = x) ∧
      (∀ x, δ ≤ VisitingWeight.weight
        (unitTrajectory flow (VisitingLoops.concatenateLoops words))
        (visitingWindow (VisitingLoops.concatenateLoops words)) χ x) := by
  obtain ⟨words, hcover⟩ := FlowAccessibility.exists_finite_visiting_words_of_spanning_flows
    chart flow hzero hflow hchart Z hC1 htime hspan O hO hne
  obtain ⟨δ, hδ, hweight⟩ := return_schedule_uniform_weight flow hzero hadd hflow
    words.toList O (by
      intro x
      obtain ⟨w, hw, hx⟩ := hcover x
      exact ⟨w, by simpa using hw, hx⟩) χ hχ hχnonneg hχone
  exact ⟨words.toList, δ, hδ, unitTrajectory_initial flow hzero _,
    unitTrajectory_return_final flow hzero hadd _, hweight⟩

end UnitInterval

section UnitSmoothWords

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_unitTrajectory (flow : I → ℝ → E ≃ₜ E)
    (hflow : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow i p.1 p.2))
    (w : List (Letter I)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => unitTrajectory flow w p.1 p.2) := by
  exact (contDiff_scheduled flow hflow w 0).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

def unitVelocity {X : Type*} (Z : I → X → E) (w : List (Letter I)) (t : ℝ) (x : X) : E :=
  duration w • wordVelocity Z w 0 (duration w * t) x

theorem unitTrajectory_hasDerivAt (flow : I → ℝ → E ≃ₜ E) (Z : I → E → E)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl E)
    (hODE : ∀ i s x, HasDerivAt (fun r => flow i r x) (Z i (flow i s x)) s)
    (w : List (Letter I)) (t : ℝ) (x : E) :
    HasDerivAt (fun s => unitTrajectory flow w s x)
      (unitVelocity Z w t (unitTrajectory flow w t x)) t := by
  exact (scheduled_hasDerivAt flow Z hzero hODE w 0 (duration w * t) x).scomp t
    (by simpa using (hasDerivAt_id t).const_mul (duration w))

theorem unitVelocity_zero_left {X : Type*} (Z : I → X → E) (w : List (Letter I))
    (t : ℝ) (ht : t ≤ 1 / duration w) (x : X) : unitVelocity Z w t x = 0 := by
  have hd := duration_pos w
  have hh : duration w * t ≤ 1 := by
    have := (le_div_iff₀ hd).mp ht
    nlinarith
  simp only [unitVelocity, wordVelocity_zero_before Z w 0 (duration w * t) (by linarith) x, smul_zero]

theorem unitVelocity_zero_right {X : Type*} (Z : I → X → E) (w : List (Letter I))
    (t : ℝ) (ht : (3 * w.length : ℝ) / duration w ≤ t) (x : X) :
    unitVelocity Z w t x = 0 := by
  have hd := duration_pos w
  have hh : (3 * w.length : ℝ) ≤ duration w * t := by
    have := (div_le_iff₀ hd).mp ht
    nlinarith
  simp only [unitVelocity, wordVelocity_zero_after Z w 0 (duration w * t) (by linarith) x, smul_zero]

/-- Every instantaneous control is in the span of the finitely many original
fields appearing in the word. Repeated occurrences do not add generators. -/
theorem wordVelocity_mem_submodule {X : Type*} (Z : I → X → E) (S : Submodule ℝ (X → E))
    (w : List (Letter I)) (hZ : ∀ a ∈ w, Z a.1.1 ∈ S) (k t : ℝ) :
    wordVelocity Z w k t ∈ S := by
  induction w generalizing k with
  | nil => exact S.zero_mem
  | cons a w ih =>
    exact S.add_mem (S.smul_mem _ (hZ a (by simp)))
      (ih (fun b hb => hZ b (by simp [hb])) (k + 1))

def controlSpace {X : Type*} (Z : I → X → E) (w : List (Letter I)) : Submodule ℝ (X → E) :=
  Submodule.span ℝ {f | ∃ a ∈ w, Z a.1.1 = f}

theorem controlSpace_finiteDimensional {X : Type*} (Z : I → X → E) (w : List (Letter I)) :
    FiniteDimensional ℝ (controlSpace Z w) := by
  apply FiniteDimensional.span_of_finite
  have hh : {f | ∃ a ∈ w, Z a.1.1 = f} = (fun a : Letter I => Z a.1.1) '' {a | a ∈ w} := by
    ext f
    simp only [mem_ofPred_eq, mem_image]
  rw [hh]
  exact w.finite_toSet.image _

theorem unitVelocity_mem_controlSpace {X : Type*} (Z : I → X → E) (w : List (Letter I)) (t : ℝ) :
    unitVelocity Z w t ∈ controlSpace Z w := by
  apply Submodule.smul_mem
  apply wordVelocity_mem_submodule
  intro a ha
  exact Submodule.subset_span ⟨a, ha, rfl⟩

theorem wordVelocity_contDiff (Z : I → E → E)
    (hZ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Z i)) (w : List (Letter I)) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => wordVelocity Z w k p.1 p.2) := by
  induction w generalizing k with
  | nil => exact contDiff_const
  | cons a w ih =>
    exact (((letterCoefficient_contDiff a k).comp contDiff_fst).smul
      ((hZ a.1.1).comp contDiff_snd)).add (ih (k + 1))

theorem unitVelocity_contDiff (Z : I → E → E)
    (hZ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Z i)) (w : List (Letter I)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => unitVelocity Z w p.1 p.2) := by
  exact contDiff_const.smul ((wordVelocity_contDiff Z hZ w 0).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))

/-- The whole time-dependent field, viewed as a map into the function space,
has closed support separated from both endpoints of the unit interval. -/
theorem unitVelocity_tsupport_subset {X : Type*} (Z : I → X → E) (w : List (Letter I)) :
    tsupport (unitVelocity Z w) ⊆ Ioo (0 : ℝ) 1 := by
  have hd := duration_pos w
  have hs : Function.support (unitVelocity Z w) ⊆
      Icc (1 / duration w) ((3 * w.length : ℝ) / duration w) := by
    intro t ht
    constructor
    · by_contra hh
      exact ht (funext (unitVelocity_zero_left Z w t (le_of_lt (lt_of_not_ge hh))))
    · by_contra hh
      exact ht (funext (unitVelocity_zero_right Z w t (le_of_lt (lt_of_not_ge hh))))
  have hc := closure_minimal hs isClosed_Icc
  have ha : 0 < 1 / duration w := one_div_pos.mpr hd
  have hb : (3 * w.length : ℝ) / duration w < 1 := by
    rw [div_lt_one hd]
    dsimp [duration]
    linarith
  exact hc.trans (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)

theorem unitVelocity_hasCompactSupport {X : Type*} (Z : I → X → E) (w : List (Letter I)) :
    HasCompactSupport (unitVelocity Z w) := by
  exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).of_isClosed_subset
    isClosed_closure ((unitVelocity_tsupport_subset Z w).trans Ioo_subset_Icc_self)

end UnitSmoothWords


section CoordinateODE

variable {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual ODE holds in every coordinate map on its domain. The input is
the ordinary coordinate ODE for each autonomous flow, only where that chart
is valid. This permits direct use on a compact surface or torus. -/
theorem scheduled_hasDerivAt_coordinates (flow : I → ℝ → X ≃ₜ X)
    (coordinates : X → E) (U : Set X) (Z : I → X → E)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hODE : ∀ i s x, flow i s x ∈ U →
      HasDerivAt (fun r => coordinates (flow i r x)) (Z i (flow i s x)) s)
    (w : List (Letter I)) (k t : ℝ) (x : X)
    (hin : scheduledHomeomorph flow w k t x ∈ U) :
    HasDerivAt (fun s => coordinates (scheduledHomeomorph flow w k s x))
      (wordVelocity Z w k t (scheduledHomeomorph flow w k t x)) t := by
  induction w generalizing k x with
  | nil => exact hasDerivAt_const t (coordinates x)
  | cons a w ih =>
    by_cases ht : t < 3 * k + 3
    · have heq : (fun s => scheduledHomeomorph flow (a :: w) k s x) =ᶠ[𝓝 t]
          (fun s => flow a.1.1 (letterClock a k s) x) := by
        filter_upwards [Iio_mem_nhds (show t < 3 * (k + 1) + 1 by linarith)] with s hs
        rw [scheduled_cons_apply, scheduled_before flow hzero w (k + 1) s (le_of_lt hs)]
        rfl
      have hv : wordVelocity Z (a :: w) k t (scheduledHomeomorph flow (a :: w) k t x) =
          letterCoefficient a k t • Z a.1.1 (flow a.1.1 (letterClock a k t) x) := by
        rw [wordVelocity, wordVelocity_zero_before Z w (k + 1) t (by linarith), add_zero,
          heq.eq_of_nhds]
      rw [hv]
      exact ((hODE a.1.1 (letterClock a k t) x (by rwa [← heq.eq_of_nhds])).scomp t
        (letterClock_hasDerivAt a k t)).congr_of_eventuallyEq (heq.fun_comp coordinates)
    · have ht' : 3 * k + 3 ≤ t := le_of_not_gt ht
      have heq : (fun s => scheduledHomeomorph flow (a :: w) k s x) =ᶠ[𝓝 t]
          (fun s => scheduledHomeomorph flow w (k + 1) s (flow a.1.1 (letterAmount a) x)) := by
        filter_upwards [Ioi_mem_nhds (show 3 * k + 2 < t by linarith)] with s hs
        rw [scheduled_cons_apply, letterClock_final a k s (le_of_lt hs)]
      have hv : wordVelocity Z (a :: w) k t (scheduledHomeomorph flow (a :: w) k t x) =
          wordVelocity Z w (k + 1) t
            (scheduledHomeomorph flow w (k + 1) t (flow a.1.1 (letterAmount a) x)) := by
        rw [wordVelocity, letterCoefficient_zero_right a k t (by linarith), zero_smul,
          zero_add, heq.eq_of_nhds]
      rw [hv]
      exact (ih (k + 1) (flow a.1.1 (letterAmount a) x) (by rwa [← heq.eq_of_nhds])).congr_of_eventuallyEq (heq.fun_comp coordinates)

theorem unitTrajectory_hasDerivAt_coordinates (flow : I → ℝ → X ≃ₜ X)
    (coordinates : X → E) (U : Set X) (Z : I → X → E)
    (hzero : ∀ i, flow i 0 = Homeomorph.refl X)
    (hODE : ∀ i s x, flow i s x ∈ U →
      HasDerivAt (fun r => coordinates (flow i r x)) (Z i (flow i s x)) s)
    (w : List (Letter I)) (t : ℝ) (x : X) (hin : unitTrajectory flow w t x ∈ U) :
    HasDerivAt (fun s => coordinates (unitTrajectory flow w s x))
      (unitVelocity Z w t (unitTrajectory flow w t x)) t := by
  exact (scheduled_hasDerivAt_coordinates flow coordinates U Z hzero hODE
    w 0 (duration w * t) x hin).scomp t
    (by simpa using (hasDerivAt_id t).const_mul (duration w))

end CoordinateODE

section ManifoldWords

variable {E H M I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (J : ModelWithCorners ℝ E H)

/-- The smooth-clock construction is also intrinsically smooth on a manifold;
in particular its use is not restricted to noncompact Euclidean state spaces. -/
theorem contMDiff_scheduled (flow : I → ℝ → M ≃ₜ M)
    (hflow : ∀ i, ContMDiff ((𝓘(ℝ, ℝ)).prod J) J (⊤ : ℕ∞)
      (fun p : ℝ × M => flow i p.1 p.2)) (w : List (Letter I)) (k : ℝ) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod J) J (⊤ : ℕ∞)
      (fun p : ℝ × M => scheduledHomeomorph flow w k p.1 p.2) := by
  induction w generalizing k with
  | nil => exact contMDiff_snd
  | cons a w ih =>
    exact (ih (k + 1)).comp (contMDiff_fst.prodMk
      ((hflow a.1.1).comp
        (((letterClock_contDiff a k).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))

theorem contMDiff_unitTrajectory (flow : I → ℝ → M ≃ₜ M)
    (hflow : ∀ i, ContMDiff ((𝓘(ℝ, ℝ)).prod J) J (⊤ : ℕ∞)
      (fun p : ℝ × M => flow i p.1 p.2)) (w : List (Letter I)) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod J) J (⊤ : ℕ∞)
      (fun p : ℝ × M => unitTrajectory flow w p.1 p.2) := by
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => duration w * t) :=
    contDiff_const.mul contDiff_id
  exact (contMDiff_scheduled J flow hflow w 0).comp
    ((hscale.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

end ManifoldWords

end
end FlowAnalysis.SmoothFlowWords
