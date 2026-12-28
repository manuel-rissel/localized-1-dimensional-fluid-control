module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Return
public import Planar.FixedMean.PhysicalTest
public import Planar.TorusCriterion.Annihilator

/-! # The physical curl space and the periodic curl annihilator criterion

The scalar space here is the entire real L² of the physical torus. In
particular, taking its orthogonal complement retains the constants.
The propagation argument uses the fixed space A directly under local saturation.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean.Data

open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open Planar.TorusCriterion PhysicalPhaseSpace PhysicalMean
open RealSmoothSobolev (SmoothField realize)
open PhysicalObservations (strong mem_strong_iff representativeField)
open PhysicalMeanZeroDensity (meanPlane meanPlane_continuous meanPlane_realize)
open Registry (L2 haar)
open Planar.Linearised.Periodic
open Planar.FourierControl (Returns LocallySaturating B disk)
open LocalTorusForcing (toTorus)
open scoped Topology InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {G : ι → C(Registry.Torus,Registry.Plane)}
  {ν T : ℝ} {f : ℝ → L2} (D : Data G ν T f) (x : L2)
local notation "μ" => Linearised.Periodic.average
local notation "𝟙ₜ" => Lp.const 2 haar (1 : ℝ)

def velocities : Submodule ℝ H1.State :=
  (D.space x).comap ((ForcedEvolution.phase 1).subtypeL.comp normalize).toLinearMap

def curls : Submodule ℝ Scalar := (D.velocities x).map H1.curl.toLinearMap

theorem velocities_iff (u : H1.State) :
    u ∈ D.velocities x ↔ (normalize u).val ∈ D.space x := Iff.rfl

theorem curls_iff (w : Scalar) :
    w ∈ D.curls x ↔ H1.pair w ∈ Subtype.val '' (D.velocities x : Set H1.State) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,Prod.ext (H1.field_eq u) rfl⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,congrArg Prod.snd he⟩

theorem curls_closed : IsClosed (D.curls x : Set Scalar) := by
  have hv : IsClosed (D.velocities x : Set H1.State) :=
    (show IsClosed (D.space x : Set FourierControl.H1) from isClosed_closure).preimage
      ((ForcedEvolution.phase 1).subtypeL.comp normalize).continuous
  have hs : IsClosed (H1.space : Set (L2 × Scalar)) := H1.residual.isClosed_ker
  rw [show (D.curls x : Set Scalar) =
      H1.pair ⁻¹' (Subtype.val '' (D.velocities x : Set H1.State)) from
    Set.ext (D.curls_iff x)]
  exact (hs.isClosedMap_subtype_val _ hv).preimage H1.pair.continuous

theorem curls_mean : D.curls x ≤ (μ).ker := by
  rintro _ ⟨u,_,rfl⟩
  exact H1.average_curl u

theorem smooth_mean (v : SmoothField) (hv : realize 1 v ∈ D.space x) :
    physicalMean v = 0 := by
  rw [← meanPlane_realize 1 v]
  apply closure_minimal (s := (strong 1 : Set FourierControl.H1)) (t := {z | meanPlane 1 z = 0}) _
    (isClosed_eq (meanPlane_continuous 1) continuous_const) (D.space_phase x hv)
  intro z hz
  obtain ⟨v,_,hm,rfl⟩ := (mem_strong_iff 1 _).mp hz
  exact (meanPlane_realize 1 v).trans hm

/-- Local saturation on a disk, rescaled to the unit chart. -/
def Patch : Prop := ∃ z : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    ∀ u : SmoothField, u ∈ solenoidalFields →
      supportedIn u (toTorus '' disk z r) → realize 1 (B u) ∈ D.space x

/-- Local propagation and the closed graph of curl imply the full
mean-zero inclusion. This direction does not require saturation of H. -/
theorem curl_of_mean (h : D.Patch x) {w : Scalar} (hw : μ w = 0) :
    w ∈ D.curls x := by
  obtain ⟨z,r,hp,hl⟩ := h
  have hc : IsClosed (D.space x : Set FourierControl.H1) := isClosed_closure
  have hr := D.periodic_euler_return x
  have hz := D.smooth_mean x
  obtain ⟨O,ho,hn,hO⟩ := local_sources hc hr hz (z := z) hp hl
  have he : strong 1 ≤ D.space x := by
    intro v hv
    obtain ⟨u,hu,hμ,rfl⟩ := (mem_strong_iff 1 _).mp hv
    exact AdjointPropagation.all_directions hc (preserves hr hz) hz ho hn hO _ hu hμ
  let u : H1.State := ⟨H1.pair w,(H1.mem_iff _).mpr ⟨rfl,hw⟩⟩
  refine ⟨u,(D.velocities_iff x u).mpr ?_,rfl⟩
  exact Submodule.topologicalClosure_minimal _ he hc
    ((mem_zeroPhase_iff _).mp (coordinates.symm u).property)

/-- The periodic curl annihilator criterion as an equality of subspaces in physical L². -/
theorem periodic_curl_annihilator (h : D.Patch x) : (D.curls x)ᗮ = ℝ ∙ (𝟙ₜ : Scalar) := by
  have he : D.curls x = (ℝ ∙ (𝟙ₜ : Scalar))ᗮ := by
    ext w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ⟨fun hw => D.curls_mean x hw,fun hw => D.curl_of_mean x h hw⟩
  rw [he,Submodule.orthogonal_orthogonal]

theorem curls_eq (h : D.Patch x) : D.curls x = (μ).ker := by
  have hc := D.curls_closed x
  have he : (D.curls x)ᗮᗮ = D.curls x := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective hc.closure_eq
  rw [← he,D.periodic_curl_annihilator x h]
  ext w
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rfl

theorem space_of_patch (h : D.Patch x) : D.space x = (strong 1).topologicalClosure := by
  refine le_antisymm (D.space_phase x) ?_
  intro v hv
  let u : Phase := ⟨v,closure_le hv⟩
  let q : ↥zeroPhase := ⟨u,(mem_zeroPhase_iff u).mpr hv⟩
  have hw : H1.curl (coordinates q) ∈ D.curls x := by
    rw [D.curls_eq x h]
    exact H1.average_curl _
  obtain ⟨y,hy,he⟩ := hw
  have h' := (D.velocities_iff x y).mp hy
  rw [H1.curl_injective he] at h'
  change (coordinates.symm (coordinates q)).val.val ∈ D.space x at h'
  rw [coordinates.symm_apply_apply] at h'
  exact h'

variable {g : ι → SmoothField} (A : Data (fun i => representativeField (g i)) ν T f)

theorem patch_of_saturation (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g)) : A.Patch x := by
  obtain ⟨z,r,hp,_,hl⟩ := hs
  exact ⟨z,r,hp,fun u hu hs => A.generated_le x hg hz (hl u hu hs)⟩

/-- With local saturation, all three fluctuation spaces coincide. -/
theorem space_eq (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g)) :
    A.space x = (strong 1).topologicalClosure := by
  exact A.space_of_patch x (A.patch_of_saturation x hg hz hs)

theorem available_eq (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g)) : A.available x = zeroPhase := by
  refine le_antisymm (fun _ h => h.1) ?_
  intro u hu
  apply A.space_available x u
  rw [A.space_eq x hg hz hs]
  exact (mem_zeroPhase_iff u).mp hu

end Planar.FixedMean.Data
