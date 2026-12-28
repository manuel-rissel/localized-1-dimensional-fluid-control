module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilyQuadratic
public import FlowAnalysis.LinearizedVorticityOperator

/-!
# The closed subspace of available family directions

We pass to the ambient Sobolev closure so that continuous linear
separation and Bochner integration can be applied there. On the smooth
solenoidal zero-mean fields, membership is equivalent to the original
uniform change of velocity for the entire compact parameter space.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev PhysicalControlMomentum
open PhysicalObservations (strong mem_strong_iff)
open PhysicalActuatorCoefficients Families

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

set_option maxHeartbeats 650000 in
def availableSubmodule (e : Evolution C(K,smoothStates m)) (hid : ∀ U, e.Relates U U) :
    Submodule ℝ (strong m) where
  carrier := {d | Available e d}
  zero_mem' := by
    intro U a
    have hz : ContinuousMap.const K (FamilyPhysical.direction m 0) = 0 := by
      ext1 p
      rfl
    rw [hz,smul_zero,add_zero]
    exact hid U
  add_mem' := fun hd hf => Available.add hd hf
  smul_mem' := fun r _ hd => Available.smul hd r

def ambient (e : Evolution C(K,smoothStates m)) (hid : ∀ U, e.Relates U U) :
    Submodule ℝ (Sobolev (m:ℝ)) :=
  ((availableSubmodule e hid).map (strong m).subtype).topologicalClosure

theorem isClosed_ambient (e : Evolution C(K,smoothStates m)) (hid : ∀ U, e.Relates U U) :
    IsClosed (ambient e hid : Set (Sobolev (m:ℝ))) := isClosed_closure

theorem mem_ambient_iff (e : Evolution C(K,smoothStates m)) (hid : ∀ U, e.Relates U U)
    (d : strong m) : d.val ∈ ambient e hid ↔ Available e d := by
  let A := {x : strong m | Available e x}
  have h := Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image A
  rw [(isClosed_available e).closure_eq] at h
  exact (Set.ext_iff.mp h d).symm

theorem momentum_zero {e : Evolution C(K,smoothStates m)} {hid : ∀ U, e.Relates U U}
    {x : Sobolev (m:ℝ)} (hx : x ∈ ambient e hid) : momentum m x = 0 := by
  have hle : ambient e hid ≤ (momentum m).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (momentum m).isClosed_ker
    rintro _ ⟨d,_,rfl⟩
    exact d.property.2
  exact hle hx

theorem idle (hν : 0 < ν) (hm : 4 ≤ m) (hg : ∀ i, g i ∈ solenoidalFields)
    (T : ℝ) (U : C(K,smoothStates m)) : (evolution K hν m g T).Relates U U := by
  apply direct hν hm hg T U 0 U
  intro p
  change _ = _ + synthesis m g 0
  rw [map_zero,add_zero]

theorem actuator_mem (hν : 0 < ν) (hm : 4 ≤ m) (hg : ∀ i, g i ∈ solenoidalFields)
    (hg0 : ∀ i, PhysicalMean.physicalMean (g i) = 0)
    (hid : ∀ U, (evolution K hν m g T).Relates U U) (i : Fin 2) :
    realize m (g i) ∈ ambient (evolution K hν m g T) hid := by
  let d : strong m := ⟨realize m (g i),(mem_strong_iff _ _).mpr ⟨g i,hg i,hg0 i,rfl⟩⟩
  apply (mem_ambient_iff _ hid d).mpr
  exact available_span hν hm hg T d (realize_mem m g _ (Submodule.subset_span (mem_range_self i)))

/-- The projected mixed term is a smooth solenoidal direction with zero
mean, and its scalar shifts are available in the strong family sense. -/
theorem mixed_mem (hν : 0 < ν) (hm : 4 ≤ m)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (u v : SmoothField) (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (hsu : selfConvection m u (smooth _) (periodic _) = 0)
    (hsv : selfConvection m v (smooth _) (periodic _) = 0)
    (ha : realize m u ∈ ambient (evolution K hν m g T) hid)
    (hb : realize m v ∈ ambient (evolution K hν m g T) hid) :
    projectedMixed m u v (smooth _) (smooth _) (periodic _) (periodic _) ∈
      ambient (evolution K hν m g T) hid := by
  let d : strong m := ⟨realize m u,realize_mem_smoothStates m u hu,momentum_zero ha⟩
  let f : strong m := ⟨realize m v,realize_mem_smoothStates m v hv,momentum_zero hb⟩
  let w := LinearizedVorticityOperator.mixed u v
  have hw : realize m w ∈ strong m := (mem_strong_iff _ _).mpr
    ⟨w,LinearizedVorticityOperator.mixed_divergence u v,
      LinearizedVorticityOperator.mixed_mean_zero u v hu hv,rfl⟩
  rw [← LinearizedVorticityOperator.realize_mixed]
  apply (mem_ambient_iff _ hid ⟨_,hw⟩).mpr
  exact available_mixed hν hm u v hu hv hsu hsv (d := d) (f := f) rfl rfl
    (LinearizedVorticityOperator.realize_mixed u v m)
    ((mem_ambient_iff _ hid d).mp ha) ((mem_ambient_iff _ hid f).mp hb)

end ControlFoundations.SmoothFamily
