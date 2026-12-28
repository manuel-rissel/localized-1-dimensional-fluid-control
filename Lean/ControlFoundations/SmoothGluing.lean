module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothDelay
public import FlowAnalysis.PhysicalControlMomentum
public import FlowAnalysis.PhysicalSobolevLowering
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Joining physical trajectories with smooth compactly supported controls

A control on the second interval is translated by the duration of the
first and added to the first control. Both controls vanish in a neighborhood
of the join. Hence no regularization is needed after the trajectories
have been joined. We also prove conservation of the spatial mean directly
for trajectories whose equation has finitely many exceptional times.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.SmoothGluing

open Set MeasureTheory Filter FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalControlWords PhysicalActuatorCoefficients PhysicalControlMomentum
open DelayedControlCoefficients

variable {m N : ℕ} {ν T S : ℝ} {g : Fin N → SmoothField}
  {x y z : Sobolev (m : ℝ)}

/-- Continuous controls supported in the open interval are admissible
for any choice of the finite exceptional set. -/
theorem admissible_of_continuous (A : Finset ℝ) {c : ℝ → Fin N → ℝ}
    (hc : Continuous c) (hs : tsupport c ⊆ Ioo 0 T) : IsAdmissible T A c := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ t i, |c t i| ≤ max B 0 := by
    intro t i
    by_cases ht : t ∈ Icc 0 T
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans ((hB t ht).trans (le_max_left _ _))
    · have hz : c t = 0 := by
        by_contra h
        exact ht (Ioo_subset_Icc_self (hs (subset_tsupport c h)))
      simp [hz]
  refine ⟨hc.stronglyMeasurable, ⟨max B 0, le_max_right _ _, hb⟩, fun _ _ => hc.continuousAt, ?_⟩
  intro i
  apply memLp_top_of_bound ((continuous_apply i).comp hc).aestronglyMeasurable (max B 0)
  exact Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hb t i)

/-- The sum of the original control and a translated second control is
smooth across the joining time and reconstructs the actual joined force. -/
theorem append_coefficients
    (a : Trajectory m ν (physicalSpan g) T x y)
    (b : Trajectory m ν (physicalSpan g) S y z) {c d : ℝ → Fin N → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcs : tsupport c ⊆ Ioo 0 T)
    (hcf : ∀ t, a.force t = ∑ i, c t i • g i)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) (hds : tsupport d ⊆ Ioo 0 S)
    (hdf : ∀ t, b.force t = ∑ i, d t i • g i) :
    IsAdmissible (T+S) (a.append b).switches (c + delay T d) ∧
    ContDiff ℝ (⊤ : ℕ∞) (c + delay T d) ∧ tsupport (c + delay T d) ⊆ Ioo 0 (T+S) ∧
    (∀ t, (a.append b).force t = ∑ i, (c + delay T d) t i • g i) := by
  obtain ⟨hd',hds'⟩ := SmoothDelay.shift a.duration_nonneg hd hds
  have hs : tsupport (c + delay T d) ⊆ Ioo 0 (T+S) :=
    (tsupport_add c (delay T d)).trans (union_subset
      (hcs.trans (Ioo_subset_Ioo le_rfl (le_add_of_nonneg_right b.duration_nonneg))) hds')
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (c + delay T d) := hc.add hd'
  refine ⟨admissible_of_continuous _ hcd.continuous hs, hcd, hs, ?_⟩
  intro t
  change join T a.force b.force t = ∑ i, (c t + delay T d t) i • g i
  rcases le_or_gt t T with ht | ht
  · rw [join_left T _ _ ht, delay_of_le T d ht, add_zero, hcf]
  · have hz : c t = 0 := by
      by_contra hn
      exact (not_lt_of_ge ht.le) (hcs (subset_tsupport c hn)).2
    rw [join_right T _ _ ht, delay_of_lt T d ht, hz, zero_add, hdf]

/-- Join the two solution intervals with the same prescribed actuator family. -/
theorem append
    (a : Trajectory m ν (physicalSpan g) T x y)
    (b : Trajectory m ν (physicalSpan g) S y z) {c d : ℝ → Fin N → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcs : tsupport c ⊆ Ioo 0 T)
    (hcf : ∀ t, a.force t = ∑ i, c t i • g i)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) (hds : tsupport d ⊆ Ioo 0 S)
    (hdf : ∀ t, b.force t = ∑ i, d t i • g i) :
    ∃ w : Trajectory m ν (physicalSpan g) (T+S) x z, ∃ e : ℝ → Fin N → ℝ,
      IsAdmissible (T+S) w.switches e ∧ ContDiff ℝ (⊤ : ℕ∞) e ∧
      tsupport e ⊆ Ioo 0 (T+S) ∧ (∀ t, w.force t = ∑ i, e t i • g i) :=
  ⟨a.append b, c + delay T d, append_coefficients a b hc hcs hcf hd hds hdf⟩

/-- Join two controlled trajectories with a prescribed total duration. -/
theorem append_of_eq
    (a : Trajectory m ν (physicalSpan g) T x y)
    (b : Trajectory m ν (physicalSpan g) S y z) {U : ℝ} (hU : T+S = U)
    {c d : ℝ → Fin N → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcs : tsupport c ⊆ Ioo 0 T)
    (hcf : ∀ t, a.force t = ∑ i, c t i • g i)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) (hds : tsupport d ⊆ Ioo 0 S)
    (hdf : ∀ t, b.force t = ∑ i, d t i • g i) :
    ∃ w : Trajectory m ν (physicalSpan g) U x z, ∃ e : ℝ → Fin N → ℝ,
      IsAdmissible U w.switches e ∧ ContDiff ℝ (⊤ : ℕ∞) e ∧
      tsupport e ⊆ Ioo 0 U ∧ (∀ t, w.force t = ∑ i, e t i • g i) := by
  subst U
  exact append a b hc hcs hcf hd hds hdf

/-- Conservation of the zeroth Fourier mode at every intermediate time,
including all exceptional times. -/
theorem conserved_at {E : Submodule ℝ SmoothField} (a : Trajectory m ν E T x y)
    (hE : ∀ f ∈ E, PhysicalMean.physicalMean f = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    momentum m (realize m (a.state s)) = momentum m x := by
  let f : ℝ → FourierLeray.Coefficient := fun t => momentum m (realize m (a.state t))
  have h := integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => 0) hs.1
    a.switches.finite_toSet.countable
    ((momentum m).continuous.comp a.state_continuous).continuousOn
    (by
      intro t ht
      have ht' : t ∈ Ioo 0 T := ⟨ht.1.1, ht.1.2.trans_le hs.2⟩
      have hd := (momentum m).hasFDerivAt.comp_hasDerivAt t (a.equation t ht' ht.2)
      rw [momentum_rhs _ _ _ _ (a.state_divergence t),
        (momentum_realize_zero_iff _ _).mpr (hE _ (a.force_mem t))] at hd
      exact hd)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  have he := sub_eq_zero.mp h.symm
  simpa only [f, a.initial] using he

/-- The terminal momentum is the initial momentum whenever every member
of the prescribed actuator family has zero spatial mean. -/
theorem conserved (a : Trajectory m ν (physicalSpan g) T x y)
    (hg : ∀ i, PhysicalMean.physicalMean (g i) = 0) :
    momentum m y = momentum m x := by
  have hE : ∀ f ∈ physicalSpan g, PhysicalMean.physicalMean f = 0 := by
    intro f hf
    apply (momentum_realize_zero_iff m f).mp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    rw [← hc, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, map_smul, (momentum_realize_zero_iff _ _).mpr (hg i), smul_zero]
  simpa only [a.terminal] using conserved_at a hE (show T ∈ Icc 0 T from
    ⟨a.duration_nonneg, le_rfl⟩)

section Lowering

open PhysicalSobolevLowering

variable {n : ℕ} {E : Submodule ℝ SmoothField} {v v₁ : SmoothField} {Y : Sobolev (n : ℝ)}

/-- Lower the Sobolev order while keeping the smooth initial value in
its direct realization. The state, force and switches are unchanged. -/
def lowerInitial (hmn : m ≤ n) (w : Trajectory n ν E T (realize n v) Y) :
    Trajectory m ν E T (realize m v) (lowerNat m n hmn Y) :=
  let a := trajectory hmn w
  { a with initial := a.initial.trans (lowerNat_realize m n hmn v) }

/-- At the joining time the terminal field may be used directly as a
smooth initial datum for the following interval. -/
def lowerToState (hmn : m ≤ n) (w : Trajectory n ν E T (realize n v) Y) :
    Trajectory m ν E T (realize m v) (realize m (w.state T)) :=
  { lowerInitial hmn w with terminal := rfl }

/-- Lower the order while keeping both smooth endpoint fields. -/
def lowerEndpoints (hmn : m ≤ n) (w : Trajectory n ν E T (realize n v) (realize n v₁)) :
    Trajectory m ν E T (realize m v) (realize m v₁) :=
  let a := lowerInitial hmn w
  { a with terminal := a.terminal.trans (lowerNat_realize m n hmn v₁) }

/-- The incoming field at the join is close to the prescribed reference
in every weaker Sobolev norm with no loss in the tolerance. -/
theorem lowerToState_error_le (hmn : m ≤ n) (w : Trajectory n ν E T (realize n v) Y)
    (b : SmoothField) :
    ‖realize m (w.state T) - realize m b‖ ≤ ‖Y - realize n b‖ := by
  have h := norm_realize_sub_le m n hmn (w.state T) b
  rwa [w.terminal] at h

end Lowering

end ControlFoundations.SmoothGluing
