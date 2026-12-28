module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Rule
public import Planar.Multiple.Endpoint
public import Planar.InteriorProof.StreamReturn
public import Planar.InteriorProof.SeedDisks
public import FlowAnalysis.GlobalVectorCalculus

/-! # Local saturation and angular momentum on bounded domains -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open FlowAnalysis.PhysicalStress (divergence)

theorem field_curl (f : Plane → ℝ) : planarCurl (Extension.field f) = Moments.lap f := by
  funext x
  change Moments.part (1,0) (Moments.part (1,0) f) x -
    fderiv ℝ (-(Moments.part (0,1) f)) x (0,1) = _
  rw [fderiv_neg]
  simp only [neg_apply,sub_neg_eq_add]
  rfl

theorem field_support (f : Plane → ℝ) : tsupport (Extension.field f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (Passage.field_off h)

/-- In the projected equation, the curl of the projected self-interaction is
the directional derivative of vorticity along the velocity. -/
def LocalConvections (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ u : Plane → Plane, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ D →
    (∀ x, divergence u x = 0) →
    ∃ v ∈ E, ⇑(curl Ω v) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (planarCurl u) x (u x)

theorem LocalConvections.patch {E L : Submodule ℝ (X Ω)} {D : Set Plane}
    (hl : LocalConvections E D) (he : E ≤ L) : PatchConvections L D := by
  intro f hf hc hs
  have hu := hc.of_isClosed_subset (isClosed_tsupport _) (field_support f)
  obtain ⟨v,hv,h⟩ := hl (Extension.field f) (Extension.field_smooth hf)
    hu ((field_support f).trans hs) (Extension.field_div hf)
  rw [field_curl] at h
  exact ⟨v,he hv,h⟩

/-- Local saturation in Definition 4.1(b), with tests in a Euclidean disk. -/
def LocallySaturating (dom : Domain Ω Γ) (H : Set (X Ω)) : Prop :=
  ∃ (z : Plane) (r : ℝ), 0 < r ∧ closure (disk z r) ⊆ Ω ∧
    LocalConvections (generated dom H) (disk z r)

variable {dom : Domain Ω Γ} {ι : Type} [Fintype ι] {w : ι → X Ω}

theorem obstruction (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (h : LocallySaturating dom (range w)) : MomentForm (Multiple.universal w) := by
  obtain ⟨z,r,hr,hi,hl⟩ := h
  exact Multiple.moment_form dom (disk_open z r) (subset_closure.trans hi)
    (disk_nonempty z hr) (disk_preconnected z r) (hl.patch (generated_available dom hw))

/-- The criterion in the absence of an angular obstruction.
The hypothesis on moments is empty for a nondisk. -/
theorem control_of_moment (c : Chart Ω Γ) (hw : ∀ i, curl Ω (w i) ∈ TestSpace Ω)
    (h : LocallySaturating dom (range w))
    (hm : ∀ o, diskAt Ω o → ∃ v ∈ Multiple.universal w, circulation v = 0 ∧ moment o v ≠ 0) :
    Multiple.Controls c w :=
  Multiple.control_of_dense dom c
    (eliminate_moment _ (Multiple.universal_closed w) (obstruction hw h) hm)

end Planar.Interior.WallEvolution
