module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyFibers
public import ControlFoundations.PhysicalApproximation
public import FlowAnalysis.ConstructedStandardEvolution

/-!
# The compact parameter argument for physical solution words

The fixed point argument uses continuity of the terminal velocity in
the parameter. It does not require a continuous choice among all words
with a given terminal velocity. Accordingly the family relation below
requires a continuous endpoint map and actual physical reachability at
each parameter, at common initial and terminal times.

For smooth initial data the free solution supplies the incoming family.
Momentum conservation and concatenation hold for every physical word.
The remaining hypothesis concerns short-time approximation by continuous
families in a single smooth direction with a varying amplitude.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FamilyPhysical

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalControlReachability PhysicalControlMomentum PhysicalEndpointExtension
open PhysicalObservations Families

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν : ℝ}

/-- The free solution at any nonnegative time defines a continuous
self-map of the smooth states endowed with their Hᵐ topology. -/
theorem free_endpoint (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ e : C(smoothStates m, smoothStates m),
      ∀ u, Reaches m ν F t u.val (e u).val := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let Ψ := CanonicalFreeEndpoint.endpoint hν D m
  let φ := extend (m : ℝ) Ψ t
  have hc : Continuous φ :=
    extend_continuous _ Ψ (CanonicalFreeEndpoint.endpoint_continuous hν D m) t
  have hcomp := extend_compatible D m Ψ (CanonicalFreeEndpoint.endpoint_compatible hν D m)
  have hr : ∀ u : smoothStates m, Reaches m ν F t u.val (φ u.val) := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m u).mp hu
    change Reaches m ν F t (realize m v) (extend (m : ℝ) Ψ t (realize m v))
    rw [hcomp t ht v hv]
    exact Reaches.of_arc (freeArc D m F v hv ht)
  exact ⟨⟨fun u => ⟨φ u.val,(hr u).smooth_end u.property⟩,
      (hc.comp continuous_subtype_val).subtype_mk _⟩,hr⟩

/-- All words in a given family have the same duration. Individual
switching times are allowed to depend on the parameter. -/
def evolution (K : Type*) [TopologicalSpace K] (hν : 0 < ν)
    (m : ℕ) (F : Submodule ℝ SmoothField) (T : ℝ) :
    Evolution C(K,smoothStates m) where
  terminalTime := T
  reaches a b U W := ∀ p, Reaches m ν F (b-a) (U p).val (W p).val
  concatenate := by
    intro a b c U V W h₁ h₂ p
    rw [show c-a = b-a + (c-b) by ring]
    exact (h₁ p).concatenate (h₂ p)
  endpoint := by
    intro a b _ _ hab U
    obtain ⟨e,he⟩ := free_endpoint hν m F (b-a) (sub_nonneg.mpr hab.le)
    exact ⟨e.comp U,fun p => he (U p)⟩

def direction (m : ℕ) : strong m →L[ℝ] smoothStates m :=
  (strong m).subtypeL.codRestrict _ fun x => x.property.1

def measure (m : ℕ) : smoothStates m →L[ℝ] Registry.L2 :=
  (realization m).comp (smoothStates m).subtypeL

/-- Actual endpoints measured in the L² space on the physical torus. -/
def attainable (m : ℕ) (ν : ℝ) (F : Submodule ℝ SmoothField) (T : ℝ)
    (x : smoothStates m) : Set Registry.L2 :=
  {u | ∃ y : smoothStates m, Reaches m ν F T x.val y.val ∧ measure m y = u}

def ScalarDirections (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField) (T : ℝ) : Prop :=
  ∀ d : strong m, ∀ U : C(K,smoothStates m), ∀ a : C(K,ℝ),
    (evolution K hν m F T).Relates U (U + a • ContinuousMap.const K (direction m d))

/-- Momentum conservation puts the actual endpoint difference in
the subspace on which one has to restrict the observations. -/
theorem variation_of_reaches {m : ℕ} {F : Submodule ℝ SmoothField}
    (hF : ∀ f ∈ F, PhysicalMean.physicalMean f = 0)
    {T : ℝ} {x y : smoothStates m}
    (hr : Reaches m ν F T x.val y.val) : measure m y - measure m x ∈ variations := by
  have hm := reaches_momentum_conserved hr hF
  have hs : y.val - x.val ∈ strong m := by
    refine ⟨(smoothStates m).sub_mem y.property x.property,?_⟩
    change momentum m (y.val - x.val) = 0
    rw [map_sub,hm,sub_self]
  change realization m y.val - realization m x.val ∈ variations
  rw [← map_sub]
  exact regular.le_topologicalClosure (realization_regular m _ hs)

def state (m : ℕ) (v : SmoothField) (hv : v ∈ solenoidalFields) : smoothStates m :=
  ⟨realize m v,realize_mem_smoothStates m v hv⟩

def freeState (hν : 0 < ν) (m : ℕ) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (t : ℝ) : smoothStates m :=
  let D := ConstructedSmoothEvolution.freeData ν hν
  state m (D.curve v t) (D.divergence v hv t)

theorem reaches_freeState (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField)
    (v : SmoothField) (hv : v ∈ solenoidalFields) {t : ℝ} (ht : 0 ≤ t) :
    Reaches m ν F t (state m v hv).val (freeState hν m v hv t).val :=
  Reaches.of_arc (freeArc (ConstructedSmoothEvolution.freeData ν hν) m F v hv ht)

set_option maxHeartbeats 600000 in
/-- The velocity at the beginning of the final interval is obtained
from the given initial velocity by the actual unforced equation. -/
def terminalData (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField)
    (hF : ∀ f ∈ F, PhysicalMean.physicalMean f = 0)
    (T : ℝ) (hT : 0 < T) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (hdir : ScalarDirections K hν m F T) :
    TerminalFiberData K (direction m) (measure m) variations (freeState hν m v hv T)
      univ (attainable m ν F T (state m v hv)) where
  evolution := evolution K hν m F T
  time_pos := hT
  incoming := fun a => ContinuousMap.const K (freeState hν m v hv a)
  incoming_continuous := by
    let D := ConstructedSmoothEvolution.freeData ν hν
    have hc : ContinuousAt (freeState hν m v hv) T :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (D.hasDerivAt v hv m T hT.le).continuousAt
    exact ContinuousMap.continuous_const'.continuousAt.comp hc
  reference := rfl
  idle := by
    intro U
    simpa only [zero_smul, add_zero] using hdir (0 : strong m) U (0 : C(K,ℝ))
  directions := fun d _ => hdir d
  endpoint_mem := by
    intro a U ha _ hU p
    have hr : Reaches m ν F T (state m v hv).val (U p).val := by
      have h := (reaches_freeState hν m F v hv ha).concatenate (hU p)
      rwa [show a + ((evolution K hν m F T).terminalTime - a) = T from
        add_sub_cancel _ _] at h
    refine ⟨⟨U p,hr,rfl⟩,?_⟩
    have h := variation_of_reaches hF (reaches_freeState hν m F v hv hT.le)
    have h' := variations.sub_mem (variation_of_reaches hF hr) h
    rwa [sub_sub_sub_cancel_right] at h'

set_option maxHeartbeats 600000 in
/-- Continuous scalar increments on the compatible parameter balls
suffice for exact projections at the prescribed time. The controls
witnessing the conclusion are finite words of actual solution arcs. -/
theorem approximate_and_match (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField)
    (hF : ∀ f ∈ F, PhysicalMean.physicalMean f = 0)
    (T : ℝ) (hT : 0 < T) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (E : Submodule ℝ Registry.L2) [FiniteDimensional ℝ E]
    (hdir : ∀ r : ℝ, 0 < r →
      ScalarDirections (closedBall (0 : (restricted E).range) r) hν m F T)
    (target : Registry.L2) (ht : Registry.Velocity target)
    (hm : Registry.mean target = Registry.mean (physical v))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : smoothStates m, Reaches m ν F T (realize m v) y.val ∧
      Registry.ordinaryL2Norm (measure m y - target) < ε ∧
      Registry.SameProjection E (measure m y) target := by
  let b := freeState hν m v hv T
  have htarget : target - measure m b ∈ variations := by
    have h := target_sub_mem ht v hv hm
    rw [← realization_realize m] at h
    have h₀ : target - measure m (state m v hv) ∈ variations := h
    have h₁ := variation_of_reaches hF (reaches_freeState hν m F v hv hT.le)
    have h₂ := variations.sub_mem h₀ h₁
    rwa [sub_sub_sub_cancel_right] at h₂
  obtain ⟨u,⟨y,hy,rfl⟩,_,he,hP⟩ := approximate_and_match_on_fiber
    (direction m) (measure m) variations (inclusion m) (fun _ => rfl)
    (inclusion_dense m) b (P E) univ dense_univ (attainable m ν F T (state m v hv))
    (fun r hr => ⟨terminalData _ hν m F hF T hT v hv (hdir r hr)⟩)
    target htarget (ε / Registry.period) (div_pos hε Registry.period_pos)
  refine ⟨y,hy,?_,(sameProjection_iff E _ _).mpr hP⟩
  rw [Registry.ordinaryL2Norm,mul_comm]
  exact (lt_div_iff₀ Registry.period_pos).mp he

end ControlFoundations.FamilyPhysical
