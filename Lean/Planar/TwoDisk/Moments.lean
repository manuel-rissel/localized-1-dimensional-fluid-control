module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Stream
public import Planar.InteriorProof.PropEquivalence

/-! # Lemma 6.1 in velocity coordinates -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open WallEvolution

variable {E : Submodule ℝ (X Ω)}

theorem local_iff_patch (hr : 0 < r) :
    LocalConvections E (disk c r) ↔ PatchConvections E (disk c r) := by
  refine ⟨fun h => h.patch le_rfl,?_⟩
  intro hp u hu hc hs hd
  obtain ⟨f,hf,hc',hs',rfl⟩ := stream hu hc hd hr hs
  rw [field_curl]
  exact hp _ hf hc' hs'

/-- The statement of Lemma 6.1 with tests ranging over the original
velocity fields, including the converse implication. -/
theorem lemma_6_1 (dom : Domain Ω Γ) (hr : 0 < r) (hs : disk c r ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) :
    LocalConvections E (disk c r) ↔ LocalCurls E (disk c r) :=
  (local_iff_patch hr).trans (patchConvections_iff_localCurls dom
    (disk_open _ _) (disk_preconnected _ _) (disk_nonempty _ hr) hs hc)

/-- Vorticity of the mixed interaction of two physical velocities. -/
def mixed (u v : Plane → Plane) : Plane → ℝ := fun x =>
  fderiv ℝ (planarCurl v) x (u x) + fderiv ℝ (planarCurl u) x (v x)

theorem mixed_fields (f g : Plane → ℝ) :
    mixed (Extension.field f) (Extension.field g) = bracket f g := by
  funext x
  rw [mixed,field_curl,field_curl,clm_apply_coordinates,clm_apply_coordinates (fderiv ℝ (lap f) x)]
  simp only [bracket,part,Extension.field,smul_eq_mul]
  ring

/-- (4.7) implies the full velocity interaction on the same disk. -/
theorem local_mixed (hr : 0 < r) (hp : LocalConvections E (disk c r))
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ disk c r)
    (hd : ∀ x, divergence u x = 0)
    (hv : ContDiff ℝ ∞ v) (hc' : HasCompactSupport v) (hs' : tsupport v ⊆ disk c r)
    (hd' : ∀ x, divergence v x = 0) :
    hasCurl E (mixed u v) := by
  obtain ⟨f,hf,h₁,h₂,rfl⟩ := stream hu hc hd hr hs
  obtain ⟨g,hg,h₃,h₄,rfl⟩ := stream hv hc' hd' hr hs'
  rw [mixed_fields]
  exact ((local_iff_patch hr).mp hp).interactions _ _ hf h₁ h₂ hg h₃ h₄

end Planar.Interior.TwoDisk
