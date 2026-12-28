module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Fields

/-! # Translation of compact steady fields -/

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
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}

/-- Move a field centred at `p` by the vector `z-p`. -/
def relocate (p z : Plane) (u : Plane → Plane) (x : Plane) := u (x + (p-z))

theorem Supported.relocate (h : Supported (disk p r) u) (z : Plane) :
    Supported (disk z r) (relocate p z u) where
  smooth := h.smooth.comp (contDiff_id.add contDiff_const)
  compact := h.compact.comp_homeomorph (Homeomorph.addRight _)
  inside := by
    intro x hx
    have hm : x + (p-z) ∈ tsupport u :=
      tsupport_comp_subset_preimage u (continuous_id.add continuous_const) hx
    have h' : Profile.sq (x + (p-z)-p) < r^2 := h.inside hm
    rwa [show x + (p-z)-p = x-z by abel] at h'
  sol := by
    intro x
    unfold TwoDisk.relocate
    rw [FlowAnalysis.VortexTransport.divergence_translate,h.sol]

theorem curl_relocate (u : Plane → Plane) (p z : Plane) :
    planarCurl (relocate p z u) = fun x => planarCurl u (x+(p-z)) := by
  funext x
  exact congrArg₂ (· - ·)
    (congrArg (fun A : Plane →L[ℝ] ℝ => A e₁)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => (u q).2) (x := x) (p-z)))
    (congrArg (fun A : Plane →L[ℝ] ℝ => A e₂)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => (u q).1) (x := x) (p-z)))

theorem Steady.relocate (h : Steady u) (p z : Plane) : Steady (relocate p z u) := by
  funext x
  rw [conv,curl_relocate,fderiv_comp_add_right (f := planarCurl u)]
  exact congrFun h (x+(p-z))

theorem field_move (hf : ContDiff ℝ ∞ f) (p z : Plane) :
    Extension.field (move (move f (-p)) z) = relocate p z (Extension.field f) := by
  funext x
  change (-part e₂ (move (move f (-p)) z) x,part e₁ (move (move f (-p)) z) x) = _
  have h (v : Plane) : part v (move (move f (-p)) z) x = part v f (x+(p-z)) := by
    exact (congrFun (part_shift v z (move_smooth hf (-p))) x).trans
      ((congrFun (part_shift v (-p) hf) (x-z)).trans
        (congrArg (part v f) (show x-z- -p = x+(p-z) by abel)))
  rw [h,h]
  rfl

theorem subdisk (hr : 0 < r) (hb : 0 < b) (h : dist (ℭ p) (ℭ c) + r ≤ b) :
    disk p r ⊆ disk c b := by
  intro x hx
  rw [mem_disk hb]
  exact (dist_triangle _ (ℭ p) _).trans_lt (by linarith [(mem_disk hr).mp hx])

theorem subdisk_same (hr : 0 < r) (h : r ≤ b) : disk c r ⊆ disk c b :=
  subdisk hr (hr.trans_le h) (by simpa)

theorem moved_inside (hr : 0 < r) (hrρ : r < ρ) (h : Supported (disk p r) u)
    (hc : c ∈ disk z (3*ρ)) : Supported (disk z (4*ρ)) (relocate p c u) :=
  (h.relocate c).mono (subdisk hr (by linarith) (by
    linarith [(mem_disk (show 0 < 3*ρ by linarith)).mp hc]))

end Planar.Interior.TwoDisk
