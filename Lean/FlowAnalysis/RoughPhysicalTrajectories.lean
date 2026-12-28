module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealOrderPhysicalTrajectories
public import FlowAnalysis.PhysicalControlMomentum
public import FlowAnalysis.DelayedControlCoefficients

@[expose] public section

/-!
# A genuine L2 initial trace followed by smooth physical control

The regularizing free-curve interface contains one actual L2 velocity curve,
continuous at its initial value, and one smooth physical representative at
positive times. The latter satisfies the unforced Navier--Stokes equation
in every natural Sobolev order. The interface asserts no inhabitant, control
property, convergence conclusion or conservation law. Conservation of the
actual mean is proved from the equation and continuity at time zero.

The controlled trajectory has a continuous L2 initial trace, a smooth spatial
representative at each positive time, and the genuine equation in its stated
nonnegative real target order away from finitely many switches. No continuity
in that higher order at the rough initial time, or identification with a
particular weak, mild or energy solution class, is asserted here.
-/

noncomputable section

namespace FlowAnalysis.RoughPhysicalTrajectories

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalControlMomentum PhysicalControlWords
open PhysicalSobolevLowering RealOrderPhysicalTrajectories
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Regularizing free evolution for one actual initial
L2 state. The same physical representative is used at every positive order. -/
structure RegularizingFreeCurve (ν : ℝ) (x : Sobolev ((0 : ℕ) : ℝ)) where
  state : ℝ → Sobolev ((0 : ℕ) : ℝ)
  continuous : ContinuousOn state (Ici 0)
  initial : state 0 = x
  smoothState : ℝ → SmoothField
  smooth_matches : ∀ t, 0 < t → realize 0 (smoothState t) = state t
  divergence : ∀ t, 0 < t → ∀ p, PhysicalStress.divergence (smoothState t : Plane → Plane) p = 0
  equation : ∀ (m : ℕ) (t : ℝ), 0 < t →
    HasDerivAt (fun q => realize m (smoothState q))
      (PhysicalControlReachability.rhs m ν (smoothState t) 0) t

namespace RegularizingFreeCurve

variable {ν : ℝ} {x : Sobolev ((0 : ℕ) : ℝ)} (D : RegularizingFreeCurve ν x)

/-- Constant extension to negative times uses only forward evolution. -/
def extension (t : ℝ) : Sobolev ((0 : ℕ) : ℝ) := D.state (max 0 t)

theorem extension_continuous : Continuous D.extension :=
  D.continuous.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left _ t)

theorem extension_eq {t : ℝ} (ht : 0 ≤ t) : D.extension t = D.state t := by
  rw [extension, max_eq_right ht]

@[simp] theorem extension_zero : D.extension 0 = x := by
  rw [D.extension_eq le_rfl, D.initial]

theorem state_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt D.state (PhysicalControlReachability.rhs 0 ν (D.smoothState t) 0) t := by
  apply (D.equation 0 t ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with q hq
  exact (D.smooth_matches q hq).symm

/-- The bounded genuine mean map removes the actual free NS derivative. -/
theorem momentum_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => momentum 0 (D.state q)) 0 t := by
  have h := (momentum 0).hasFDerivAt.comp_hasDerivAt t (D.state_hasDerivAt ht)
  simpa only [Function.comp_def, momentum_rhs 0 ν (D.smoothState t) 0 (D.divergence t ht),
    map_zero] using h

/-- Conservation includes the rough initial endpoint by L2 continuity;
no derivative of the solution at time zero is required. -/
theorem momentum_conserved {t : ℝ} (ht : 0 ≤ t) :
    momentum 0 (D.state t) = momentum 0 x := by
  have hc : ContinuousOn (fun q => momentum 0 (D.state q)) (Icc 0 t) :=
    (momentum 0).continuous.comp_continuousOn (D.continuous.mono (fun _ h => h.1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun q hq => D.momentum_hasDerivAt hq.1) (intervalIntegrable_const (c := (0 : FourierLeray.Coefficient)))
  have hz : momentum 0 (D.state t) - momentum 0 x = 0 := by
    simpa only [intervalIntegral.integral_zero, D.initial] using h.symm
  exact sub_eq_zero.mp hz

theorem mean_smoothState (r : ℝ) {t : ℝ} (ht : 0 < t) :
    mean (realizeReal r (D.smoothState t)).val = mean x.val := by
  have h := D.momentum_conserved ht.le
  rw [← D.smooth_matches t ht] at h
  simpa only [momentum_apply, realize_underlying, realizeReal_underlying] using h

/-- The same positive-time physical free equation in any real target order. -/
theorem equation_real (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => realizeReal r (D.smoothState q))
      (rhsReal r ν (D.smoothState t) 0) t := by
  have h := lower_hasDerivAt r (Nat.ceil r : ℝ) (Nat.le_ceil r)
    (D.equation (Nat.ceil r) t ht)
  simpa only [lower_realize, lower_rhs] using h

end RegularizingFreeCurve

/-- An actual controlled velocity with a continuous L2 initial trace and
smooth physical positive-time values. The finite-switch equation is in Hr. -/
structure Trajectory (r ν : ℝ) (E : Submodule ℝ SmoothField)
    (T : ℝ) (x : Sobolev ((0 : ℕ) : ℝ)) (y : Sobolev r) where
  order_nonneg : 0 ≤ r
  duration_pos : 0 < T
  state : ℝ → Sobolev ((0 : ℕ) : ℝ)
  state_continuous : Continuous state
  smoothState : ℝ → SmoothField
  state_matches : ∀ t, 0 < t → realize 0 (smoothState t) = state t
  force : ℝ → SmoothField
  switches : Finset ℝ
  force_measurable : StronglyMeasurable (fun t => realizeReal r (force t))
  force_continuous : ∀ t, t ∉ switches → ContinuousAt (fun q => realizeReal r (force q)) t
  force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realizeReal r (force t)‖ ≤ C
  force_mem : ∀ t, force t ∈ E
  state_divergence : ∀ t, 0 < t → ∀ p, divergence (smoothState t : Plane → Plane) p = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches →
    HasDerivAt (fun q => realizeReal r (smoothState q)) (rhsReal r ν (smoothState t) (force t)) t
  initial : state 0 = x
  terminal : realizeReal r (smoothState T) = y

/-- The actual L2 state is the lowering of its positive-time Hr realization. -/
theorem state_eq_lower {r ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} (w : Trajectory r ν E T x y)
    {t : ℝ} (ht : 0 < t) :
    lower ((0 : ℕ) : ℝ) r (by simpa only [Nat.cast_zero] using w.order_nonneg) (realizeReal r (w.smoothState t)) = w.state t := by
  rw [lower_realizeReal, realizeReal_nat 0]
  exact w.state_matches t ht

/-- The represented L2 velocity itself satisfies the genuine equation,
not only its smooth positive-time representative. -/
theorem state_hasDerivAt {r ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} (w : Trajectory r ν E T x y)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hs : t ∉ w.switches) :
    HasDerivAt w.state
      (PhysicalControlReachability.rhs 0 ν (w.smoothState t) (w.force t)) t := by
  have h := lower_hasDerivAt ((0 : ℕ) : ℝ) r
    (by simpa only [Nat.cast_zero] using w.order_nonneg) (w.equation t ht hs)
  have h' : HasDerivAt (fun q => realize 0 (w.smoothState q))
      (PhysicalControlReachability.rhs 0 ν (w.smoothState t) (w.force t)) t := by
    simpa only [lower_realizeReal, lower_rhsReal, realizeReal_nat 0, rhsReal_nat 0] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht.1] with q hq
  exact (w.state_matches q hq).symm

theorem terminal_state {r ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} (w : Trajectory r ν E T x y) :
    lower ((0 : ℕ) : ℝ) r (by simpa only [Nat.cast_zero] using w.order_nonneg) y =
      w.state T := by
  have h := congrArg (lower ((0 : ℕ) : ℝ) r
    (by simpa only [Nat.cast_zero] using w.order_nonneg)) w.terminal
  exact h.symm.trans (state_eq_lower w w.duration_pos)

/-- The existing real-order controlled trajectory is also an actual globally
continuous L2 physical curve, by the genuine Sobolev contraction. -/
theorem smooth_trajectory_L2_continuous {r ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev r} (w : RealOrderPhysicalTrajectories.Trajectory r ν E T x y) :
    Continuous (fun t => realize 0 (w.state t)) := by
  have h := (lower ((0 : ℕ) : ℝ) r (by simpa only [Nat.cast_zero] using w.order_nonneg)).continuous.comp w.state_continuous
  simpa only [Function.comp_def, lower_realizeReal, realizeReal_nat 0] using h

/-- A genuine regularizing free interval followed by the already constructed
physical control, with exact matching, duration and positive-time equation. -/
def prepend {r ν τ S : ℝ} {E : Submodule ℝ SmoothField} {x : Sobolev ((0 : ℕ) : ℝ)}
    {y : Sobolev r} (D : RegularizingFreeCurve ν x) (hτ : 0 < τ)
    (w : RealOrderPhysicalTrajectories.Trajectory r ν E S
      (realizeReal r (D.smoothState τ)) y) : Trajectory r ν E (τ + S) x y := by
  have hmatch : D.smoothState τ = w.state 0 :=
    (realizeReal_injective r w.initial).symm
  have hmatchL2 : D.extension τ = realize 0 (w.state 0) := by
    rw [D.extension_eq hτ.le, ← D.smooth_matches τ hτ]
    exact congrArg (realize 0) hmatch
  refine {
    order_nonneg := w.order_nonneg
    duration_pos := add_pos_of_pos_of_nonneg hτ w.duration_nonneg
    state := join τ D.extension (fun t => realize 0 (w.state t))
    state_continuous := join_continuous τ _ _ D.extension_continuous
      (smooth_trajectory_L2_continuous w) hmatchL2
    smoothState := join τ D.smoothState w.state
    state_matches := ?_
    force := join τ (fun _ => 0) w.force
    switches := DelayedControlCoefficients.switches τ w.switches
    force_measurable := ?_
    force_continuous := ?_
    force_bounded := ?_
    force_mem := ?_
    state_divergence := ?_
    equation := ?_
    initial := ?_
    terminal := ?_ }
  · intro t ht
    by_cases hleft : t ≤ τ
    · rw [join_left τ _ _ hleft, join_left τ _ _ hleft, D.extension_eq ht.le]
      exact D.smooth_matches t ht
    · rw [join_right τ _ _ (lt_of_not_ge hleft), join_right τ _ _ (lt_of_not_ge hleft)]
  · have h := join_stronglyMeasurable τ (fun _ : ℝ => realizeReal r (0 : SmoothField))
      (fun t => realizeReal r (w.force t)) stronglyMeasurable_const w.force_measurable
    change StronglyMeasurable (fun t =>
      if t ≤ τ then realizeReal r (0 : SmoothField) else realizeReal r (w.force (t - τ))) at h
    simpa only [PhysicalControlWords.join, apply_ite] using h
  · intro t ht
    rcases lt_or_gt_of_ne (DelayedControlCoefficients.ne_switch τ w.switches ht) with hl | hr
    · have h : ContinuousAt (fun _ : ℝ => realizeReal r (0 : SmoothField)) t := continuousAt_const
      apply h.congr_of_eventuallyEq
      exact (join_eventually_left τ (fun _ => 0) w.force hl).fun_comp (realizeReal r)
    · have h := (w.force_continuous (t - τ)
        (DelayedControlCoefficients.shift_not_mem τ w.switches ht)).comp
          (f := fun q : ℝ => q - τ) (x := t) (continuousAt_id.sub continuousAt_const)
      apply h.congr_of_eventuallyEq
      exact (join_eventually_right τ (fun _ => 0) w.force hr).fun_comp (realizeReal r)
  · obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨C, hC, fun t => ?_⟩
    by_cases ht : t ≤ τ
    · rw [join_left τ _ _ ht, map_zero, norm_zero]
      exact hC
    · rw [join_right τ _ _ (lt_of_not_ge ht)]
      exact hb (t - τ)
  · intro t
    by_cases ht : t ≤ τ
    · rw [join_left τ _ _ ht]
      exact E.zero_mem
    · rw [join_right τ _ _ (lt_of_not_ge ht)]
      exact w.force_mem (t - τ)
  · intro t ht p
    by_cases hleft : t ≤ τ
    · rw [join_left τ _ _ hleft]
      exact D.divergence t ht p
    · rw [join_right τ _ _ (lt_of_not_ge hleft)]
      exact w.state_divergence (t - τ) p
  · intro t ht hs
    rcases lt_or_gt_of_ne (DelayedControlCoefficients.ne_switch τ w.switches hs) with hl | hr
    · rw [join_left τ _ _ hl.le, join_left τ _ _ hl.le]
      apply (D.equation_real r ht.1).congr_of_eventuallyEq
      exact (join_eventually_left τ D.smoothState w.state hl).fun_comp (realizeReal r)
    · rw [join_right τ _ _ hr, join_right τ _ _ hr]
      have htime : t - τ ∈ Ioo 0 S := ⟨sub_pos.mpr hr, by linarith [ht.2]⟩
      have h := (w.equation (t - τ) htime
        (DelayedControlCoefficients.shift_not_mem τ w.switches hs)).scomp t
          ((hasDerivAt_id t).sub_const τ)
      simp only [one_smul] at h
      apply h.congr_of_eventuallyEq
      exact (join_eventually_right τ D.smoothState w.state hr).fun_comp (realizeReal r)
  · rw [join_left τ _ _ hτ.le, D.extension_zero]
  · rw [join_right_of_le τ D.smoothState w.state hmatch
      (le_add_of_nonneg_right w.duration_nonneg), add_sub_cancel_left]
    exact w.terminal

@[simp] theorem prepend_force {r ν τ S : ℝ} {E : Submodule ℝ SmoothField} {x : Sobolev ((0 : ℕ) : ℝ)}
    {y : Sobolev r} (D : RegularizingFreeCurve ν x) (hτ : 0 < τ)
    (w : RealOrderPhysicalTrajectories.Trajectory r ν E S
      (realizeReal r (D.smoothState τ)) y) :
    (prepend D hτ w).force = join τ (fun _ => 0) w.force := rfl

@[simp] theorem prepend_switches {r ν τ S : ℝ} {E : Submodule ℝ SmoothField} {x : Sobolev ((0 : ℕ) : ℝ)}
    {y : Sobolev r} (D : RegularizingFreeCurve ν x) (hτ : 0 < τ)
    (w : RealOrderPhysicalTrajectories.Trajectory r ν E S
      (realizeReal r (D.smoothState τ)) y) :
    (prepend D hτ w).switches = DelayedControlCoefficients.switches τ w.switches := rfl

/-- Every physical force property holding for zero and for the old force
holds for the glued force. This includes localization and zero spatial mean. -/
theorem prepend_force_property {r ν τ S : ℝ} {E : Submodule ℝ SmoothField} {x : Sobolev ((0 : ℕ) : ℝ)}
    {y : Sobolev r} (D : RegularizingFreeCurve ν x) (hτ : 0 < τ)
    (w : RealOrderPhysicalTrajectories.Trajectory r ν E S
      (realizeReal r (D.smoothState τ)) y)
    (P : SmoothField → Prop) (hzero : P 0) (hw : ∀ t, P (w.force t)) :
    ∀ t, P ((prepend D hτ w).force t) := by
  intro t
  rw [prepend_force]
  by_cases ht : t ≤ τ
  · rw [join_left τ _ _ ht]
    exact hzero
  · rw [join_right τ _ _ (lt_of_not_ge ht)]
    exact hw (t - τ)

/-- Literal delayed versions of the same coefficients reconstruct the glued
physical force and remain bounded, measurable and continuous off switches. -/
theorem prepend_coefficients {N : ℕ} {r ν τ S : ℝ} {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
    (g : Fin N → SmoothField) (D : RegularizingFreeCurve ν x) (hτ : 0 < τ)
    (w : RealOrderPhysicalTrajectories.Trajectory r ν (PhysicalActuatorCoefficients.physicalSpan g) S
      (realizeReal r (D.smoothState τ)) y)
    (c : ℝ → Fin N → ℝ)
    (hc : PhysicalActuatorCoefficients.IsAdmissible S w.switches c)
    (hrec : ∀ t, w.force t = ∑ i, c t i • g i) :
    PhysicalActuatorCoefficients.IsAdmissible (τ + S) (prepend D hτ w).switches
        (DelayedControlCoefficients.delay τ c) ∧
      ∀ t, (prepend D hτ w).force t = ∑ i, DelayedControlCoefficients.delay τ c t i • g i := by
  exact ⟨DelayedControlCoefficients.admissible hc,
    DelayedControlCoefficients.delay_reconstruct τ g w.force c hrec⟩

end FlowAnalysis.RoughPhysicalTrajectories
