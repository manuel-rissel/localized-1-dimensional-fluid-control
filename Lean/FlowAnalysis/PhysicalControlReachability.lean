module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalPhaseSpace
public import FlowAnalysis.PhysicalScaling
public import FlowAnalysis.SmoothFreeEvolution

@[expose] public section

/-!
# Reachability by actual physical Navier--Stokes solution pieces

An arc contains an actual smooth periodic physical state and force, the
genuine Sobolev Navier--Stokes derivative equation, continuity up to both
endpoints, and membership of the physical force in its prescribed subspace.
Reachability is defined as a finite concatenation of these arcs. Its endpoint
smoothness, nonnegative duration and concatenation law are proved by induction.

Forces are continuous on each closed piece and hence bounded there. Finite
concatenations allow the expected jumps between pieces; no global C1 matching
at a control switch is imposed. No PDE existence, availability, endpoint
replacement or singular-limit assertion is a field of the arc definition.
-/

noncomputable section

namespace FlowAnalysis.PhysicalControlReachability

open Set RealSmoothSobolev PhysicalPhaseSpace PhysicalStress
open TorusSobolev PhysicalQuadratic ViscousProfiles
open Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The actual projected NS velocity derivative at a physical state and
physical forcing. The forcing itself, before projection, is constrained. -/
def rhs (m : ℕ) (ν : ℝ) (u f : SmoothField) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (realize m f) -
    ν • viscousSobolev m u (smooth u) (periodic u) -
    selfConvection m u (smooth u) (periodic u)

/-- A concrete physical solution piece on [0,T]. All temporal claims are
restricted to this interval; no backwards viscous evolution is assumed. -/
structure Arc (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    (T : ℝ) (x y : Sobolev (m : ℝ)) where
  duration_nonneg : 0 ≤ T
  state : ℝ → SmoothField
  force : ℝ → SmoothField
  state_continuous : ContinuousOn (fun t => realize m (state t)) (Icc 0 T)
  force_continuous : ContinuousOn (fun t => realize m (force t)) (Icc 0 T)
  state_divergence : ∀ t ∈ Icc 0 T, ∀ p,
    divergence (state t : Plane → Plane) p = 0
  force_mem : ∀ t ∈ Icc 0 T, force t ∈ E
  equation : ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun r => realize m (state r)) (rhs m ν (state t) (force t)) t
  initial : realize m (state 0) = x
  terminal : realize m (state T) = y

namespace Arc

variable {m : ℕ} {ν T : ℝ} {E F : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y)

include a in
theorem initial_mem_smoothStates : x ∈ smoothStates m := by
  rw [← a.initial]
  exact realize_mem_smoothStates m _ (a.state_divergence 0 ⟨le_rfl, a.duration_nonneg⟩)

include a in
theorem terminal_mem_smoothStates : y ∈ smoothStates m := by
  rw [← a.terminal]
  exact realize_mem_smoothStates m _ (a.state_divergence T ⟨a.duration_nonneg, le_rfl⟩)

/-- Continuity of the actual physical force on its compact time interval
provides its own finite bound; it is not an extra control hypothesis. -/
theorem force_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ‖realize m (a.force t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn a.force_continuous
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  exact (hC t ht).trans (le_max_left _ _)

include a in
theorem zero_duration_endpoints (hT : T = 0) : x = y := by
  exact a.initial.symm.trans
    ((congrArg (fun t => realize m (a.state t)) hT.symm).trans a.terminal)

/-- Enlarging the physical actuator subspace keeps exactly the same solution
and exactly the same physical force. -/
def enlarge (hEF : E ≤ F) : Arc m ν F T x y where
  duration_nonneg := a.duration_nonneg
  state := a.state
  force := a.force
  state_continuous := a.state_continuous
  force_continuous := a.force_continuous
  state_divergence := a.state_divergence
  force_mem := fun t ht => hEF (a.force_mem t ht)
  equation := a.equation
  initial := a.initial
  terminal := a.terminal

@[simp] theorem enlarge_state (hEF : E ≤ F) : (a.enlarge hEF).state = a.state := rfl

@[simp] theorem enlarge_force (hEF : E ≤ F) : (a.enlarge hEF).force = a.force := rfl

end Arc

/-- A finite concatenation of actual physical solution pieces. The induction
rule appends a single actual arc to the preceding physical word. -/
inductive Reaches (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField) :
    ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ) → Prop
  | refl (x) : Reaches m ν E 0 x x
  | appendArc {t T x y z} : Reaches m ν E t x y →
      Nonempty (Arc m ν E T y z) → Reaches m ν E (t + T) x z

namespace Reaches

variable {m : ℕ} {ν : ℝ} {E F : Submodule ℝ SmoothField}
    {t s : ℝ} {x y z : Sobolev (m : ℝ)}

theorem of_arc (a : Arc m ν E t x y) : Reaches m ν E t x y := by
  simpa only [zero_add] using appendArc (refl x) ⟨a⟩

theorem duration_nonneg (h : Reaches m ν E t x y) : 0 ≤ t := by
  induction h with
  | refl => exact le_rfl
  | appendArc _ ha ih => exact add_nonneg ih ha.some.duration_nonneg

theorem smooth_end (h : Reaches m ν E t x y) (hx : x ∈ smoothStates m) :
    y ∈ smoothStates m := by
  induction h with
  | refl => exact hx
  | appendArc _ ha _ => exact ha.some.terminal_mem_smoothStates

/-- Finite physical words concatenate with the exact sum of their durations.
This property is proved from actual arc concatenation, not assumed for an
otherwise uninterpreted reachable-set relation. -/
theorem concatenate (h₁ : Reaches m ν E t x y) (h₂ : Reaches m ν E s y z) :
    Reaches m ν E (t + s) x z := by
  induction h₂ with
  | refl => simpa only [add_zero] using h₁
  | @appendArc s T y z w hrest ha ih =>
    simpa only [add_assoc] using appendArc (ih h₁) ha

theorem enlarge (hEF : E ≤ F) (h : Reaches m ν E t x y) : Reaches m ν F t x y := by
  induction h with
  | refl => exact refl _
  | appendArc _ ha ih => exact appendArc ih ⟨ha.some.enlarge hEF⟩

theorem zero_duration_endpoints (h : Reaches m ν E 0 x y) : x = y := by
  generalize ht : (0 : ℝ) = t at h
  induction h with
  | refl => rfl
  | @appendArc t T x y z hrest ha ih =>
    have hnonneg := hrest.duration_nonneg
    have hTnonneg := ha.some.duration_nonneg
    have htzero : t = 0 := by linarith
    have hTzero : T = 0 := by linarith
    exact (ih htzero.symm).trans (ha.some.zero_duration_endpoints hTzero)

end Reaches

/-- If two successive actual arc endpoints have equal Hm realizations,
their physical smooth fields agree pointwise at the join. -/
theorem physical_matching_at_join (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    {T S : ℝ} {x y z : Sobolev (m : ℝ)}
    (a : Arc m ν E T x y) (b : Arc m ν E S y z) : a.state T = b.state 0 :=
  realize_injective m (a.terminal.trans b.initial.symm)

/-- Constant physical controls require no additional boundedness premise. -/
def constantForceArc (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → SmoothField) (f : SmoothField) (hf : f ∈ E)
    (hu : ContinuousOn (fun t => realize m (u t)) (Icc 0 T))
    (hdiv : ∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0)
    (heq : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun r => realize m (u r)) (rhs m ν (u t) f) t) :
    Arc m ν E T (realize m (u 0)) (realize m (u T)) where
  duration_nonneg := hT
  state := u
  force := fun _ => f
  state_continuous := hu
  force_continuous := continuousOn_const
  state_divergence := hdiv
  force_mem := fun _ _ => hf
  equation := heq
  initial := rfl
  terminal := rfl

/-- The standard unforced trajectory supplies an actual zero-force
arc, with no further reachability compatibility hypothesis. -/
def freeArc {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    Arc m ν E T (realize m v) (realize m (D.curve v T)) where
  duration_nonneg := hT
  state := D.curve v
  force := fun _ => 0
  state_continuous := SmoothFreeEvolution.continuousOn_interval D m v hv T
  force_continuous := continuousOn_const
  state_divergence := fun t _ => D.divergence v hv t
  force_mem := fun _ _ => E.zero_mem
  equation := by
    intro t ht
    simpa only [rhs, SmoothFreeEvolution.rhs, map_zero, zero_sub, neg_smul] using
      D.hasDerivAt v hv m t ht.1.le
  initial := SmoothFreeEvolution.realize_initial D m v
  terminal := rfl

theorem short_idle {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) (x : Sobolev (m : ℝ))
    (hx : x ∈ smoothStates m) (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ t, 0 < t ∧ t < τ ∧ ∃ y, Reaches m ν E t x y ∧ ‖y - x‖ < ε := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hlim : Tendsto (fun t => realize m (D.curve v t)) (𝓝[>] 0) (𝓝 (realize m v)) := by
    simpa only [D.initial] using
      (SmoothFreeEvolution.continuousAt_zero D m v hv).tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖realize m (D.curve v t) - realize m v‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hlim.eventually (Metric.ball_mem_nhds _ hε)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < τ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htτ, hclose⟩ := (hpositive.and (hsmall.and hnear)).exists
  exact ⟨t, ht, htτ, realize m (D.curve v t), Reaches.of_arc (freeArc D m E v hv ht.le), hclose⟩

/-- A concrete instance of the abstract reachability interface. The standard
free solution data are parameters; the relation laws are proved
about actual finite physical Navier--Stokes solution words. -/
def reachability {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) : Reachability (Sobolev (m : ℝ)) where
  smooth := smoothStates m
  reaches := Reaches m ν E
  smooth_end := fun hx h => h.smooth_end hx
  concatenate := fun h₁ h₂ => h₁.concatenate h₂
  short_idle := short_idle D m E

@[simp] theorem reachability_smooth {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) : (reachability D m E).smooth = smoothStates m := rfl

@[simp] theorem reachability_reaches {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) (t : ℝ) (x y : Sobolev (m : ℝ)) :
    (reachability D m E).reaches t x y ↔ Reaches m ν E t x y := Iff.rfl

/-- A compatible actual free endpoint map reaches its endpoint in exactly
its stated positive duration; this is derived from the actual free arc. -/
theorem free_reaches {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (t : ℝ) (ht : 0 < t) (x : Sobolev (m : ℝ))
    (hx : x ∈ (reachability D m E).smooth) :
    (reachability D m E).reaches t x (Φ t x) := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [hΦ t ht.le v hv]
  exact Reaches.of_arc (freeArc D m E v hv ht.le)

theorem available_smooth_divergence {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) (v : SmoothField)
    (hv : (reachability D m E).Available (realize m v)) :
    ∀ p, divergence (v : Plane → Plane) p = 0 :=
  available_smooth_divergence_zero m (reachability D m E) le_rfl v hv

/-- An actual constant-force physical solution gives a reachable endpoint
without asking for a separate endpoint-map or reachability assumption. -/
theorem constant_force_reaches (m : ℕ) (ν : ℝ) (E : Submodule ℝ SmoothField)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → SmoothField) (f : SmoothField) (hf : f ∈ E)
    (udot : ℝ → Sobolev (m : ℝ))
    (hdiv : ∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0)
    (htime : ∀ t ∈ Icc 0 T, HasDerivAt (fun r => realize m (u r)) (udot t) t)
    (heq : ∀ t ∈ Icc 0 T, udot t +
      ν • viscousSobolev m (u t) (smooth _) (periodic _) +
      selfConvection m (u t) (smooth _) (periodic _) = projection (m : ℝ) (realize m f)) :
    Reaches m ν E T (realize m (u 0)) (realize m (u T)) := by
  apply Reaches.of_arc
  apply constantForceArc m ν E hT u f hf
    (fun t ht => (htime t ht).continuousAt.continuousWithinAt) hdiv
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hval : udot t = rhs m ν (u t) f := by
    calc
      _ = (projection (m : ℝ) (realize m f) -
          selfConvection m (u t) (smooth _) (periodic _)) -
          ν • viscousSobolev m (u t) (smooth _) (periodic _) :=
        eq_sub_of_add_eq (eq_sub_of_add_eq (heq t ht'))
      _ = _ := by unfold rhs; abel
  rw [← hval]
  exact htime t ht'

end FlowAnalysis.PhysicalControlReachability
