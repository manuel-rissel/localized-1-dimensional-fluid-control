module
public import SingleControl.Theorems.OverlapStress
public import SingleControl.Theorems.CountingRank
public import Planar.Linearised.WallProjection

/-! # The projected overlap stress in either bounded-domain topology -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Overlap
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Counting
open Planar Planar.Interior WallEvolution
open Planar.Interior.Shifts (disk)
open TwoDisk (wall wall_interacts relocate)
open Planar.Overlap (vortex Entry)
open Planar.Linearised.Wall (project project_smooth field_of_smooth)
open FlowAnalysis.PhysicalStress (stressDivergence stressDivergence_contDiff)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff

variable {Ω Γ : Set Plane} {s r ρ : ℝ} {p z : Plane}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

local notation "μ" => volume.restrict Ω

/-- Project the actual stress divergence, with no separation assumption
on the initial vortex. Its curl determines the velocity in order one. -/
theorem bounded (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V)
    (hE : IsClosed (E : Set V)) (hi : Interacts dom (E.comap j.toLinearMap))
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ Ω)
    (ht : ∀ x ∈ disk z (3*ρ), ∃ w : X Ω, j w ∈ E ∧
      ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ (relocate p x (vortex s p) - vortex s p))
    (S : Entry → Plane → ℝ) (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hc : ∀ i, HasCompactSupport (S i)) (he : ∀ i, tsupport (S i) ⊆ disk z (ρ-r)) :
    ∃ (F : H Ω) (w : X Ω), (⇑F =ᵐ[μ] vectorEquiv ∘ stressDivergence S) ∧
      (⇑(curl Ω w) =ᵐ[μ] planarCurl (stressDivergence S)) ∧
      project Ω F = val Ω w ∧ j w ∈ E := by
  have hclosed : IsClosed (E.comap j.toLinearMap : Set (X Ω)) := hE.preimage j.continuous
  have hm := stress (A := wall (E.comap j.toLinearMap)) dom.isOpen
    (closed_vorticities dom hclosed)
    (fun _ _ hu hv h₁ h₂ h₃ => bounded_member.mpr (wall_interacts hi hu hv h₁ h₂ h₃))
    hs hsr hr hz ht S hS hc he
  obtain ⟨w,hw,hcurl⟩ := bounded_member.mp hm
  obtain ⟨F,hF⟩ := field_of_smooth dom _ (stressDivergence_contDiff hS)
  refine ⟨F,w,?_,hcurl,?_,hw⟩
  · filter_upwards [hF] with x hx
    rw [hx,Function.comp_apply,vectorEquiv_apply]
    ext i
    fin_cases i <;> simp [vector]
  rw [project_smooth dom _ (stressDivergence_contDiff hS) F hF _ hcurl]
  change val Ω (reconstruction dom.curl_bijective (curl Ω w)) = val Ω w
  rw [reconstruction_curl]

end SingleControl.Theorems.Overlap
