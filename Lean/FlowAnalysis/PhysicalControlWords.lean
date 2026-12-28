module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalControlReachability

@[expose] public section

/-!
# Literal bounded physical controls for finite solution words

Each finite word of actual Navier--Stokes arcs is assembled into one physical
state curve and one physical force. The state is continuous, the force is
strongly measurable and bounded, and the genuine Sobolev differential equation
holds away from finitely many switching times. The force stays in the original
physical actuator subspace before Leray projection. This supplies actual
piecewise classical controlled trajectories, not an assumed concatenation law
for an uninterpreted endpoint relation.
-/

noncomputable section

namespace FlowAnalysis.PhysicalControlWords

open Set Filter MeasureTheory RealSmoothSobolev PhysicalPhaseSpace
open PhysicalControlReachability TorusSobolev PhysicalStress
open scoped Topology

abbrev Plane := ℝ × ℝ

def clamp (T t : ℝ) : ℝ := max 0 (min t T)

theorem clamp_continuous (T : ℝ) : Continuous (clamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clamp_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

theorem clamp_eventually_eq {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    clamp T =ᶠ[𝓝 t] id := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact clamp_eq ⟨hs.1.le, hs.2.le⟩

/-- A literal piecewise classical physical controlled trajectory. The curves
are extended constantly outside their relevant pieces; the equation is only
claimed inside the physical time interval and off a finite switching set. -/
structure Trajectory (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    (T : ℝ) (x y : Sobolev (m : ℝ)) where
  duration_nonneg : 0 ≤ T
  state : ℝ → SmoothField
  force : ℝ → SmoothField
  switches : Finset ℝ
  state_continuous : Continuous (fun t => realize m (state t))
  force_measurable : StronglyMeasurable (fun t => realize m (force t))
  force_continuous : ∀ t, t ∉ switches → ContinuousAt (fun r => realize m (force r)) t
  force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realize m (force t)‖ ≤ C
  force_mem : ∀ t, force t ∈ E
  state_divergence : ∀ t p, divergence (state t : Plane → Plane) p = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches →
    HasDerivAt (fun r => realize m (state r)) (rhs m ν (state t) (force t)) t
  initial : realize m (state 0) = x
  terminal : realize m (state T) = y

/-- A single actual arc has a literal globally continuous extension obtained
by clamping time, without solving the PDE backwards. -/
def ofArc {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y) : Trajectory m ν E T x y where
  duration_nonneg := a.duration_nonneg
  state := fun t => a.state (clamp T t)
  force := fun t => a.force (clamp T t)
  switches := ∅
  state_continuous := a.state_continuous.comp_continuous (clamp_continuous T)
    (clamp_mem a.duration_nonneg)
  force_measurable := (a.force_continuous.comp_continuous (clamp_continuous T)
    (clamp_mem a.duration_nonneg)).stronglyMeasurable
  force_continuous := fun t _ => (a.force_continuous.comp_continuous (clamp_continuous T)
    (clamp_mem a.duration_nonneg)).continuousAt
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := a.force_bounded
    exact ⟨C, hC, fun t => hb (clamp T t) (clamp_mem a.duration_nonneg t)⟩
  force_mem := fun t => a.force_mem (clamp T t) (clamp_mem a.duration_nonneg t)
  state_divergence := fun t => a.state_divergence (clamp T t) (clamp_mem a.duration_nonneg t)
  equation := by
    intro t ht _
    rw [clamp_eq ⟨ht.1.le, ht.2.le⟩]
    apply (a.equation t ht).congr_of_eventuallyEq
    filter_upwards [clamp_eventually_eq ht] with r hr
    rw [hr]
    rfl
  initial := by rw [clamp_eq ⟨le_rfl, a.duration_nonneg⟩]; exact a.initial
  terminal := by rw [clamp_eq ⟨a.duration_nonneg, le_rfl⟩]; exact a.terminal

/-- The physical value of the first curve is retained at the switching time.
For states the endpoints agree, while forces are allowed to jump. -/
def join {X : Type*} (T : ℝ) (f g : ℝ → X) (t : ℝ) : X :=
  if t ≤ T then f t else g (t - T)

theorem join_left {X : Type*} (T : ℝ) (f g : ℝ → X) {t : ℝ} (ht : t ≤ T) :
    join T f g t = f t := ite_eq_left ht

theorem join_right {X : Type*} (T : ℝ) (f g : ℝ → X) {t : ℝ} (ht : T < t) :
    join T f g t = g (t - T) := ite_eq_right ht.not_ge

theorem join_right_of_le {X : Type*} (T : ℝ) (f g : ℝ → X)
    (hmatch : f T = g 0) {t : ℝ} (ht : T ≤ t) :
    join T f g t = g (t - T) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp only [join_left T f g le_rfl, sub_self, hmatch]
  · exact join_right T f g hlt

theorem join_eventually_left {X : Type*} (T : ℝ) (f g : ℝ → X)
    {t : ℝ} (ht : t < T) : join T f g =ᶠ[𝓝 t] f := by
  filter_upwards [Iio_mem_nhds ht] with r hr
  exact join_left T f g hr.le

theorem join_eventually_right {X : Type*} (T : ℝ) (f g : ℝ → X)
    {t : ℝ} (ht : T < t) : join T f g =ᶠ[𝓝 t] (fun r => g (r - T)) := by
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact join_right T f g hr

theorem join_continuous {X : Type*} [TopologicalSpace X]
    (T : ℝ) (f g : ℝ → X) (hf : Continuous f) (hg : Continuous g)
    (hmatch : f T = g 0) : Continuous (join T f g) := by
  apply hf.if ?_ (hg.comp (continuous_id.sub continuous_const))
  intro t ht
  have htT : t = T := by simpa only [show {r : ℝ | r ≤ T} = Iic T from rfl,
    frontier_Iic, mem_singleton_iff] using ht
  subst t
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_self] using hmatch

theorem join_stronglyMeasurable {X : Type*} [TopologicalSpace X]
    (T : ℝ) (f g : ℝ → X) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (join T f g) :=
  hf.ite measurableSet_Iic (hg.comp_measurable (measurable_id.sub_const T))

namespace Trajectory

variable {m : ℕ} {ν T S : ℝ} {E : Submodule ℝ SmoothField}
    {x y z : Sobolev (m : ℝ)}

theorem physical_match (a : Trajectory m ν E T x y) (b : Trajectory m ν E S y z) :
    a.state T = b.state 0 := realize_injective m (a.terminal.trans b.initial.symm)

/-- The exact global physical state and bounded physical force obtained by
concatenation. The finite exceptional set is explicitly translated and united. -/
def append (a : Trajectory m ν E T x y) (b : Trajectory m ν E S y z) :
    Trajectory m ν E (T + S) x z := by
  classical
  let switches : Finset ℝ := insert T (a.switches ∪ b.switches.image (fun t => T + t))
  have hleft : ∀ t, t ∉ switches → t ∉ a.switches := by
    intro t ht ha
    exact ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
  have hright : ∀ t, t ∉ switches → t - T ∉ b.switches := by
    intro t ht hb
    apply ht
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t - T, hb, by ring⟩
  have hne : ∀ t, t ∉ switches → t ≠ T := by
    intro t ht he
    subst t
    exact ht (Finset.mem_insert_self _ _)
  refine {
    duration_nonneg := add_nonneg a.duration_nonneg b.duration_nonneg
    state := join T a.state b.state
    force := join T a.force b.force
    switches := switches
    state_continuous := ?_
    force_measurable := ?_
    force_continuous := ?_
    force_bounded := ?_
    force_mem := ?_
    state_divergence := ?_
    equation := ?_
    initial := ?_
    terminal := ?_ }
  · have h := join_continuous T (fun t => realize m (a.state t))
      (fun t => realize m (b.state t)) a.state_continuous b.state_continuous
      (a.terminal.trans b.initial.symm)
    change Continuous (fun t =>
      if t ≤ T then realize m (a.state t) else realize m (b.state (t - T))) at h
    simpa only [join, apply_ite] using h
  · have h := join_stronglyMeasurable T (fun t => realize m (a.force t))
      (fun t => realize m (b.force t)) a.force_measurable b.force_measurable
    change StronglyMeasurable (fun t =>
      if t ≤ T then realize m (a.force t) else realize m (b.force (t - T))) at h
    simpa only [join, apply_ite] using h
  · intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with hlt | hgt
    · apply (a.force_continuous t (hleft t ht)).congr_of_eventuallyEq
      exact (join_eventually_left T a.force b.force hlt).fun_comp (realize m)
    · have h : ContinuousAt (fun r : ℝ => realize m (b.force (r - T))) t :=
        (b.force_continuous (t - T) (hright t ht)).comp
          (f := fun r : ℝ => r - T) (x := t)
          (show ContinuousAt (fun r : ℝ => r - T) t from
            continuousAt_id.sub continuousAt_const)
      apply h.congr_of_eventuallyEq
      exact (join_eventually_right T a.force b.force hgt).fun_comp (realize m)
  · obtain ⟨A, hA, ha⟩ := a.force_bounded
    obtain ⟨B, hB, hb⟩ := b.force_bounded
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro t
    by_cases ht : t ≤ T
    · rw [join_left T a.force b.force ht]
      exact (ha t).trans (le_max_left _ _)
    · rw [join_right T a.force b.force (lt_of_not_ge ht)]
      exact (hb (t - T)).trans (le_max_right _ _)
  · intro t
    by_cases ht : t ≤ T
    · rw [join_left T a.force b.force ht]
      exact a.force_mem t
    · rw [join_right T a.force b.force (lt_of_not_ge ht)]
      exact b.force_mem (t - T)
  · intro t p
    by_cases ht : t ≤ T
    · rw [join_left T a.state b.state ht]
      exact a.state_divergence t p
    · rw [join_right T a.state b.state (lt_of_not_ge ht)]
      exact b.state_divergence (t - T) p
  · intro t ht hswitch
    rcases lt_or_gt_of_ne (hne t hswitch) with hlt | hgt
    · rw [join_left T a.state b.state hlt.le, join_left T a.force b.force hlt.le]
      apply (a.equation t ⟨ht.1, hlt⟩ (hleft t hswitch)).congr_of_eventuallyEq
      exact (join_eventually_left T a.state b.state hlt).fun_comp (realize m)
    · rw [join_right T a.state b.state hgt, join_right T a.force b.force hgt]
      have htime : t - T ∈ Ioo 0 S := ⟨sub_pos.mpr hgt, by linarith [ht.2]⟩
      have h := (b.equation (t - T) htime (hright t hswitch)).scomp t
        ((hasDerivAt_id t).sub_const T)
      simp only [one_smul] at h
      apply h.congr_of_eventuallyEq
      exact (join_eventually_right T a.state b.state hgt).fun_comp (realize m)
  · rw [join_left T a.state b.state a.duration_nonneg]
    exact a.initial
  · rw [join_right_of_le T a.state b.state (a.physical_match b)
      (le_add_of_nonneg_right b.duration_nonneg), add_sub_cancel_left]
    exact b.terminal

end Trajectory

/-- The empty physical word is the constant state over a zero-length time
interval. It asserts no stationary Navier--Stokes equation for that state. -/
def zeroTrajectory (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    Trajectory m ν E 0 (realize m v) (realize m v) where
  duration_nonneg := le_rfl
  state := fun _ => v
  force := fun _ => 0
  switches := ∅
  state_continuous := continuous_const
  force_measurable := stronglyMeasurable_const
  force_continuous := fun _ _ => continuousAt_const
  force_bounded := ⟨0, le_rfl, fun _ => by simp only [map_zero, norm_zero, le_refl]⟩
  force_mem := fun _ => E.zero_mem
  state_divergence := fun _ => hv
  equation := by intro t ht _; linarith [ht.1, ht.2]
  initial := rfl
  terminal := rfl

/-- Every finite actual arc word carries one literal continuous physical
state and one bounded piecewise continuous physical force with exact endpoints. -/
theorem exists_trajectory {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (h : Reaches m ν E T x y)
    (hx : x ∈ smoothStates m) : Nonempty (Trajectory m ν E T x y) := by
  induction h with
  | refl x =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨zeroTrajectory m ν E v hv⟩
  | appendArc _ ha ih => exact ⟨(ih hx).some.append (ofArc ha.some)⟩

namespace Trajectory

variable {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Trajectory m ν E T x y)

/-- The unprojected physical forcing is an actual L-infinity function in
the genuine Sobolev realization. This follows from its proved measurability
and its finite-word bound. -/
theorem force_memLp_top : MemLp (fun t => realize m (a.force t)) ⊤
    (volume.restrict (Icc 0 T)) := by
  obtain ⟨C, _, hb⟩ := a.force_bounded
  exact memLp_top_of_bound a.force_measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb)

/-- A finite switching set has zero Lebesgue measure, so the actual strong
derivative equation is valid almost everywhere on the full physical interval. -/
theorem hasDerivAt_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    HasDerivAt (fun r => realize m (a.state r)) (rhs m ν (a.state t) (a.force t)) t := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ (a.switches : Set ℝ) :=
    a.switches.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hnot
  exact a.equation t ht hnot

theorem equation_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    deriv (fun r => realize m (a.state r)) t +
      ν • ViscousProfiles.viscousSobolev m (a.state t) (smooth _) (periodic _) +
      PhysicalQuadratic.selfConvection m (a.state t) (smooth _) (periodic _) =
      projection (m : ℝ) (realize m (a.force t)) := by
  filter_upwards [a.hasDerivAt_ae] with t ht
  rw [ht.deriv]
  unfold rhs
  abel

/-- Common support belongs to the original physical profiles and survives
all switches without applying a support claim to their Leray projections. -/
theorem force_tsupport_subset (K : Set Plane)
    (hE : ∀ f ∈ E, tsupport (f : Plane → Plane) ⊆ K) (t : ℝ) :
    tsupport (a.force t : Plane → Plane) ⊆ K := hE _ (a.force_mem t)

end Trajectory

/-- Concrete endpoint reachability supplies a single admissible bounded
physical force together with its literal continuous state and a.e. equation. -/
theorem exists_bounded_controlled_trajectory {m : ℕ} {ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev (m : ℝ)}
    (h : Reaches m ν E T x y) (hx : x ∈ smoothStates m) :
    ∃ a : Trajectory m ν E T x y,
      MemLp (fun t => realize m (a.force t)) ⊤ (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (fun r => realize m (a.state r))
          (rhs m ν (a.state t) (a.force t)) t := by
  obtain ⟨a⟩ := exists_trajectory h hx
  exact ⟨a, a.force_memLp_top, a.hasDerivAt_ae⟩

end FlowAnalysis.PhysicalControlWords
