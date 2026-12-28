module

public import SingleControl.Theorems.RankTransportODE
public import SingleControl.Theorems.CountingRank

/-! # The original disk and its four-dimensional image -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

/-- The full preimage of the classes of smooth tests in the patch. -/
def localSpace (E : Submodule ℝ (X Ω)) (D : Set Plane) :=
  vorticities E ⊔ patchTests Ω D

theorem localSpace_eq (dom : Domain Ω Γ) (ho : IsOpen D) (hn : D.Nonempty)
    (hi : D ⊆ Ω) (hl : LocalCurls E D) :
    ∃ F : MomentVector →ₗ[ℝ] Scalar Ω, (∀ a, F a ∈ patchTests Ω D) ∧
      localSpace E D = enlarged (vorticities E) F := by
  obtain ⟨S,hS⟩ := match_four_moments dom ho hi hn
  let F := (patchTests Ω D).subtype.comp S
  refine ⟨F,fun a => (S a).property,le_antisymm
    (sup_le (sub_enlarged _ _) ?_) ?_⟩
  · intro f hf
    refine mem_enlarged.mpr ⟨fourMoments dom f,hl _
      ((patchTests Ω D).sub_mem hf (S _).property) ?_⟩
    intro p
    rw [LocalMoments.pairing dom,inner_sub_right,sub_eq_zero]
    exact (hS f p).symm
  intro f hf
  obtain ⟨a,ha⟩ := mem_enlarged.mp hf
  exact Submodule.mem_sup.mpr ⟨_,ha,F a,(S a).property,sub_add_cancel _ _⟩

theorem localSpace_closed (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D) :
    IsClosed (localSpace E D : Set (Scalar Ω)) := by
  obtain ⟨F,_,he⟩ := localSpace_eq dom ho hn hi hl
  rw [he]
  exact enlarged_closed (Counting.closed_vorticities dom hc) F

/-- Density inside an open patch. This also applies when the supported
source is only known to be in L². -/
theorem supported_mem (hc : IsClosed (N : Set (Scalar Ω)))
    (ho : IsOpen D) (hi : D ⊆ Ω) (hp : patchTests Ω D ≤ N) {g : Scalar Ω}
    (hg : ∀ᵐ x ∂volume.restrict Ω, x ∉ D → g x = 0) : g ∈ N := by
  apply Submodule.topologicalClosure_minimal N le_rfl hc
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro v hv
  have he := zero_from_patch_tests ho hi v
    (fun f hf => (Submodule.mem_orthogonal' N v).mp hv f (hp hf))
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [he,hg] with x hx hy
  by_cases h : x ∈ D
  · rw [hx h,inner_zero_left,Pi.zero_apply]
  rw [hy h,inner_zero_right,Pi.zero_apply]

theorem linearized_derivative {f : Scalar Ω} (hf : f ∈ patchTests Ω Ω)
    (e : VorticityEvolution Ω D) (t : ℝ) :
    HasDerivAt (fun r => e.U r f) (e.U t (e.transport f + e.correction f)) t := by
  have hh := (e.U t).hasFDerivAt.comp_hasDerivAt 0 (e.generator f hf)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [Function.comp_def,zero_add,← e.add,add_zero] using hh

theorem vorticities_invariant (he : e.Invariant E) (t : ℝ)
    {f : Scalar Ω} (hf : f ∈ vorticities E) : e.U t f ∈ vorticities E := by
  obtain ⟨v,hv,rfl⟩ := hf
  obtain ⟨w,hw,h⟩ := he t v hv
  exact ⟨w,hw,h.symm⟩

end SingleControl.Theorems.RankTransport
