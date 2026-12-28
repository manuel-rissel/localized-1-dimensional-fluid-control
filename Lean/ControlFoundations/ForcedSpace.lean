module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PairedFree
public import ControlFoundations.ForcedPhase
public import ControlFoundations.FamilySteps

/-!
# Compact families in the closed solenoidal phase space

The incoming velocity can have exactly the prescribed Sobolev order.
Only the directions used to generate the subspace are initially smooth.
The closure is taken after requiring a common time scale for each
compact family.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedSpace

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference PhysicalControlMomentum ForcedEvolution
open PhysicalObservations (strong)
open Families

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T : ℝ} {m : ℕ}

def direction (m : ℕ) : strong m →L[ℝ] phase m :=
  (strong m).subtypeL.codRestrict _ fun x => (smoothStates m).le_topologicalClosure x.property.1

structure Model (e : Evolution C(K,phase m)) (_hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ) : Prop where
  idle : ∀ U, e.Relates U U
  mono : MonotoneOn Q (Icc (0:ℝ) e.terminalTime)
  cont : ContinuousOn Q (Icc (0:ℝ) e.terminalTime)
  real : ∀ x : phase m, TorusReal.IsReal x.val.val
  free : ∀ M, 0 ≤ M → PairedReference.FreeComparison e (fun U p => (U p).val) D Q M
    (ForcedStability.rate m ν (M+1))

/-- The amplitude is allowed to vary continuously over a compact parameter
space. Both the incoming family and its small perturbations are measured
in the uniform Hᵐ norm. -/
def Available (e : Evolution C(K,phase m)) (d : strong m) : Prop :=
  ∀ U : C(K,phase m), ∀ a : C(K,ℝ),
    e.Relates U (U + a • ContinuousMap.const K (direction m d))

theorem Available.add {e : Evolution C(K,phase m)} {d f : strong m}
    (hd : Available e d) (hf : Available e f) : Available e (d+f) := by
  intro U a
  have h := e.trans (hd U a) (hf _ a)
  have he : U + a • ContinuousMap.const K (direction m d) +
      a • ContinuousMap.const K (direction m f) =
      U + a • ContinuousMap.const K (direction m (d+f)) := by
    ext1 p
    change U p + a p • direction m d + a p • direction m f =
      U p + a p • direction m (d+f)
    rw [map_add,smul_add,add_assoc]
  rwa [he] at h

theorem Available.smul {e : Evolution C(K,phase m)} {d : strong m}
    (hd : Available e d) (r : ℝ) : Available e (r • d) := by
  intro U a
  have h := hd U (a * ContinuousMap.const K r)
  have he : U + (a * ContinuousMap.const K r) • ContinuousMap.const K (direction m d) =
      U + a • ContinuousMap.const K (direction m (r • d)) := by
    ext1 p
    change U p + (a p * r) • direction m d = U p + a p • direction m (r • d)
    rw [map_smul,smul_smul]
  rwa [he] at h

theorem isClosed_available (e : Evolution C(K,phase m)) :
    IsClosed {d : strong m | Available e d} := by
  apply isClosed_of_closure_subset
  intro d hd U a
  let F := fun f : strong m => U + a • ContinuousMap.const K (direction m f)
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (U.continuous.comp continuous_snd).add
      ((a.continuous.comp continuous_snd).smul ((direction m).continuous.comp continuous_fst))
  exact closure_minimal (s := {f : strong m | Available e f})
    (t := F ⁻¹' {Y | e.Relates U Y}) (fun _ h => h U a)
    ((e.isClosed_targets U).preimage hc) hd

set_option maxHeartbeats 650000 in
def availableSubmodule (e : Evolution C(K,phase m)) (hid : ∀ U, e.Relates U U) :
    Submodule ℝ (strong m) where
  carrier := {d | Available e d}
  zero_mem' := by
    intro U a
    have hz : ContinuousMap.const K (direction m 0) = 0 := by
      ext1 p
      rfl
    rw [hz,smul_zero,add_zero]
    exact hid U
  add_mem' := fun hd hf => Available.add hd hf
  smul_mem' := fun r _ hd => Available.smul hd r

def ambient (e : Evolution C(K,phase m)) (hid : ∀ U, e.Relates U U) :
    Submodule ℝ (Sobolev (m:ℝ)) :=
  ((availableSubmodule e hid).map (strong m).subtype).topologicalClosure

theorem isClosed_ambient (e : Evolution C(K,phase m)) (hid : ∀ U, e.Relates U U) :
    IsClosed (ambient e hid : Set (Sobolev (m:ℝ))) := isClosed_closure

theorem mem_ambient_iff (e : Evolution C(K,phase m)) (hid : ∀ U, e.Relates U U)
    (d : strong m) : d.val ∈ ambient e hid ↔ Available e d := by
  let A := {x : strong m | Available e x}
  have h := Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image A
  rw [(isClosed_available e).closure_eq] at h
  exact (Set.ext_iff.mp h d).symm

theorem momentum_zero {e : Evolution C(K,phase m)} {hid : ∀ U, e.Relates U U}
    {x : Sobolev (m:ℝ)} (hx : x ∈ ambient e hid) : momentum m x = 0 := by
  have hle : ambient e hid ≤ (momentum m).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (momentum m).isClosed_ker
    rintro _ ⟨d,_,rfl⟩
    exact d.property.2
  exact hle hx

set_option maxHeartbeats 500000 in
/-- A continuous jump taking values in the available subspace is
implementable as a whole family. Compactness gives the finite sum
of available directions with continuous scalar amplitudes. -/
theorem jump_relates [T2Space K] (e : Evolution C(K,phase m))
    (hid : ∀ U, e.Relates U U) (W : C(K,phase m))
    (hs : ∀ p, (W p).val ∈ smoothStates m) (hW : ∀ p, (W p).val ∈ ambient e hid) (U : C(K,phase m)) :
    e.Relates U (U+W) := by
  let M := availableSubmodule e hid
  let d : K → strong m := fun p => ⟨(W p).val,hs p,momentum_zero (hW p)⟩
  have hc : Continuous d := (continuous_subtype_val.comp W.continuous).subtype_mk _
  have hd : ∀ p, d p ∈ M := fun p => (mem_ambient_iff e hid (d p)).mp (hW p)
  let D : C(K,M) := ⟨fun p => ⟨d p,hd p⟩,hc.subtype_mk hd⟩
  let j : M →L[ℝ] phase m := (direction m).comp M.subtypeL
  have hdir : ∀ y ∈ (univ : Set M), ∀ V : C(K,phase m), ∀ a : C(K,ℝ),
      e.Relates V (V + a • ContinuousMap.const K (j y)) := by
    intro y _ V a
    exact (show Available e y.val from y.property) V a
  have he : (ContinuousLinearMap.compLeftContinuous ℝ K j) D = W := by
    ext1 p
    rfl
  simpa only [he] using relates_add_of_dense_image e hid j univ dense_univ hdir U D


omit [CompactSpace K] in
private theorem slice {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    {f : K × I → X} (hf : Continuous f) (i : I) :
    Continuous (fun p => f (p,i)) :=
  hf.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 600000 in
theorem jumps_of_mem [T2Space K] (e : Evolution C(K,phase m))
    (hid : ∀ U, e.Relates U U) (v : K → Reference ν T)
    (hf : Continuous (fun z : K × Icc (0:ℝ) T => realize m (field (v z.1).force z.2)))
    (hmem : ∀ p, ∀ t ∈ Icc (0:ℝ) T,
      projection (m:ℝ) (realize m (field (v p).force t)) ∈ ambient e hid) :
    PairedReference.Jumps e (fun U p => (U p).val) v := by
  intro t ht Δ _ U
  let W := fun p => Δ • projection (m:ℝ) (realize m (field (v p).force t))
  have hs (p) : W p ∈ smoothStates m := by
    apply (smoothStates m).smul_mem
    rw [← realize_projectedField]
    exact realize_mem_smoothStates m _ (projectedField_divergence _ _)
  have hc : Continuous W := by
    have h : Continuous (fun p => realize m (field (v p).force t)) :=
      slice hf ⟨t,ht⟩
    exact ((projection (m:ℝ)).continuous.comp h).const_smul Δ
  let Z : C(K,phase m) := ⟨fun p => ⟨W p,(smoothStates m).le_topologicalClosure (hs p)⟩,
    hc.subtype_mk _⟩
  exact ⟨U+Z,jump_relates e hid Z hs (fun p => (ambient e hid).smul_mem Δ (hmem p t ht)) U,
    fun _ => rfl⟩

end ControlFoundations.ForcedSpace
