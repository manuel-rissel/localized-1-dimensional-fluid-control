module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Family
public import Planar.FixedMean.Coordinates

/-! # Available increments and their closed span

First test each direction against all compact metric parameter spaces.
The closed space of all available fluctuations contains the closure A
of its smooth directions. We keep the two spaces distinct.
-/

@[expose] public noncomputable section
namespace Planar.FixedMean.Data
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry (L2 Torus)
open PhysicalObservations (strong)
open Families ForcedSpace
open Planar.FourierControl (H1)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T : ℝ} {f : ℝ → L2} (D : Data G ν T f) (x : L2)

def available : Submodule ℝ Phase where
  carrier := {d | d ∈ zeroPhase ∧ ∀ (K : Type) [MetricSpace K] [CompactSpace K]
    (a : C(K,ℝ)), D.shift x (a • ContinuousMap.const K d)}
  zero_mem' := by
    refine ⟨zeroPhase.zero_mem,?_⟩
    intro K _ _ a
    apply (D.shift_iff x _).mpr
    intro u
    have h : ContinuousMap.const K (0 : Phase) = 0 := rfl
    rw [h,smul_zero,add_zero]
    exact D.idle x K u
  add_mem' := by
    intro d e hd he
    refine ⟨zeroPhase.add_mem hd.1 he.1,?_⟩
    intro K _ _ a
    apply (D.shift_iff x _).mpr
    intro u
    have h := (D.auxiliary x K).trans ((D.shift_iff x _).mp (hd.2 K a) u)
      ((D.shift_iff x _).mp (he.2 K a) _)
    rw [add_assoc,← smul_add] at h
    exact h
  smul_mem' := by
    intro r d hd
    refine ⟨zeroPhase.smul_mem r hd.1,?_⟩
    intro K _ _ a
    have he : a • ContinuousMap.const K (r • d) =
        (a * ContinuousMap.const K r) • ContinuousMap.const K d := by
      ext1 p
      exact (mul_smul (a p) r d).symm
    rw [he]
    exact hd.2 K _

theorem available_iff (d : Phase) :
    d ∈ D.available x ↔ d ∈ zeroPhase ∧ ∀ (K : Type) [MetricSpace K] [CompactSpace K]
      (a : C(K,ℝ)), D.shift x (a • ContinuousMap.const K d) := Iff.rfl

theorem closed_available : IsClosed (D.available x : Set Phase) := by
  apply isClosed_of_closure_subset
  intro d hd
  refine ⟨closure_minimal (s := (D.available x : Set Phase)) (t := (zeroPhase : Set Phase))
    (fun _ h => h.1) (erase - ContinuousLinearMap.id ℝ Phase).isClosed_ker hd,?_⟩
  intro K _ _ a
  apply (D.shift_iff x _).mpr
  intro u
  let F := fun t : Phase => u + a • ContinuousMap.const K t
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (u.continuous.comp continuous_snd).add
      ((a.continuous.comp continuous_snd).smul continuous_fst)
  exact closure_minimal (s := (D.available x : Set Phase))
    (t := F ⁻¹' {w | (D.auxiliary x K).Relates u w})
    (fun _ h => (D.shift_iff x _).mp (h.2 K a) u)
    (((D.auxiliary x K).isClosed_targets u).preimage hF) hd

/-- Smooth directions satisfying the fixed-data test. -/
def directions : Submodule ℝ (strong 1) := (D.available x).comap (direction 1).toLinearMap

theorem directions_iff (d : strong 1) :
    d ∈ D.directions x ↔ ∀ (K : Type) [MetricSpace K] [CompactSpace K],
      Available (D.auxiliary x K) d := by
  constructor
  · intro h K _ _ u a
    exact (D.shift_iff x _).mp (((D.available_iff x _).mp h).2 K a) u
  · intro h
    refine ⟨(mem_zeroPhase _).mpr (erase_direction d),?_⟩
    intro K _ _ a
    exact (D.shift_iff x _).mpr fun u => h K u a

/-- The closed space A of available velocities. On the torus the integral condition is automatic. -/
def space : Submodule ℝ H1 := ((D.directions x).map (strong 1).subtype).topologicalClosure

theorem space_phase : D.space x ≤ (strong 1).topologicalClosure :=
  Submodule.topologicalClosure_mono (by rintro _ ⟨d,_,rfl⟩; exact d.property)

theorem space_available (u : Phase) (hu : u.val ∈ D.space x) : u ∈ D.available x := by
  have h := Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image
    (D.available x : Set Phase)
  rw [(D.closed_available x).closure_eq] at h
  apply (Set.ext_iff.mp h u).mpr
  exact closure_mono (s := ((D.directions x).map (strong 1).subtype : Set H1))
    (t := Subtype.val '' (D.available x : Set Phase))
    (by rintro _ ⟨d,hd,rfl⟩; exact ⟨direction 1 d,hd,rfl⟩) hu

theorem mem_space (d : strong 1) : d.val ∈ D.space x ↔ d ∈ D.directions x :=
  ⟨fun h => D.space_available x (direction 1 d) h,
    fun h => subset_closure (show d.val ∈ ((D.directions x).map (strong 1).subtype : Set H1)
      from ⟨d,h,rfl⟩)⟩

theorem space_le (K : Type) [MetricSpace K] [CompactSpace K]
    (hid : ∀ u, (D.auxiliary x K).Relates u u) :
    D.space x ≤ ambient (D.auxiliary x K) hid := by
  apply Submodule.topologicalClosure_minimal _ _ (isClosed_ambient _ hid)
  rintro _ ⟨d,h,rfl⟩
  exact (mem_ambient_iff _ hid d).mpr ((D.directions_iff x d).mp h K)

/-- The earlier uniform-in-the-incoming-mean criterion is sufficient. -/
theorem full_le : ContinuousControls.space D.visc D.time
    (Periodic.order_one_approx D.force D.real)
    (Periodic.OrderOne.free_endpoint D.visc D.force D.real) G ≤ D.space x := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨d,h,rfl⟩
  refine ⟨d,(D.directions_iff x d).mpr ?_,rfl⟩
  intro K _ _ u a
  exact extend_relates _ _ _ (h K u a)

/-- Continuous families of possibly nonsmooth available increments.
No pointwise choice of controls is used. -/
theorem family_shift {K : Type} [MetricSpace K] [CompactSpace K]
    (w : C(K,Phase)) (hw : ∀ p, w p ∈ D.available x) : D.shift x w := by
  let Z := D.available x
  let W : C(K,Z) := ⟨fun p => ⟨w p,hw p⟩,w.continuous.subtype_mk _⟩
  apply (D.shift_iff x _).mpr
  intro u
  exact relates_add_of_dense_image (D.auxiliary x K) (D.idle x K) Z.subtypeL univ dense_univ
    (fun d _ v a => (D.shift_iff x _).mp (((D.available_iff x d.val).mp d.property).2 K a) v)
    u W

end Planar.FixedMean.Data
