module

public import SingleControl.Theorems.CountingPoints
public import SingleControl.EnergyMoments
import Mathlib.Tactic.Linarith

/-! # Counting exceptional points in bounded domains -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts TwoDisk WallEvolution
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)} {u : Plane → Plane}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

/-- By invertibility of curl this is the preimage under reconstruction. -/
def vorticities (E : Submodule ℝ (X Ω)) := E.map (curl Ω).toLinearMap

theorem mem_vorticities (dom : Domain Ω Γ) (f : Scalar Ω) :
    f ∈ vorticities E ↔ reconstruction dom.curl_bijective f ∈ E := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    change reconstruction _ (curl Ω w) ∈ E
    rwa [reconstruction_curl]
  intro h
  exact ⟨_,h,curl_reconstruction _ _⟩

theorem bounded_member {b : Plane → ℝ} :
    Member (vorticities E) b ↔ hasCurl E b := by
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
    exact ⟨w,hw,he⟩
  rintro ⟨w,hw,he⟩
  exact ⟨_,⟨w,hw,rfl⟩,he⟩

theorem wall_of_member (dom : Domain Ω Γ) (hu : Supported Ω u)
    (h : Member (vorticities E) (planarCurl u)) : u ∈ wall E := by
  obtain ⟨w,hw,he⟩ := bounded_member.mp h
  obtain ⟨v,hv,hv'⟩ := hu.jet dom
  have e : v = w := dom.curl_bijective.1 (Lp.ext (hv'.trans he.symm))
  exact ⟨v,e.symm ▸ hw,hv⟩

theorem bounded_interaction (dom : Domain Ω Γ) (hi : Interacts dom E) :
    Interaction (vorticities E) := by
  intro u v hu hv hs h₁ h₂
  exact bounded_member.mpr (wall_interacts hi hu hv hs (wall_of_member dom hu h₁)
    (wall_of_member dom hv h₂))

/-- The precise two-rank estimate for either energy topology. The finite
codimension here concerns all L² vorticities, not only local tests. -/
theorem bounded_count (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W)
    [Module.Finite ℝ (Scalar Ω ⧸ vorticities (W.comap j.toLinearMap))] :
    let E := W.comap j.toLinearMap
    let S := exceptional Ω (LocalConvections E)
    S.Finite ∧ S.ncard ≤ 2 * Module.finrank ℝ (Scalar Ω ⧸ vorticities E) := by
  let E := W.comap j.toLinearMap
  have he : IsClosed (E : Set (X Ω)) := hc.preimage j.continuous
  refine exceptional_bound dom.isOpen
    (bounded_interaction dom (interacts he hs.pull)) ?_
  intro p ρ hr hD ht
  obtain ⟨hψ,hn,hi,_⟩ := radial hr
  exact (Disk.lemma_5_1_bounded dom j hc (by linarith : 0 < ρ/2)
    (by linarith : ρ/2 < ρ) hD hψ hn hi hψ hn hi
    (fun y hy z hz => bounded_member.mp (ht y hy z hz))).2

end SingleControl.Counting
