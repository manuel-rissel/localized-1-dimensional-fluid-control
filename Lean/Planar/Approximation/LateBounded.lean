module

public import Planar.Approximation.Bounded
public import Planar.Approximation.LateMatching

/-! # Late endpoint selectors on a bounded domain -/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι : Type} [Fintype ι] {P : Profiles c ι}
  {ν T a b : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1800000

/-- The paper's assumption (3.5) supplies these selectors. -/
theorem Hypothesis.late (hu : Hypothesis P ν T x F) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : X Ω →L[ℝ] E) :
    LateSelectors L.range T (comparison dom) (before P ν x F) :=
  (uniform_of_approximation hν hf hu).late hT

/-- Proposition 3.3 for arbitrary volume and boundary profiles, using
only local endpoint selectors. The energy velocity at the switch is
tangent to the boundary and is continued by the free evolution. -/
theorem proposition_3_3_late (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : X Ω →L[ℝ] E)
    (hu : LateSelectors L.range T (comparison dom) (before P ν x F))
    (v : X Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ attainable P ν T x F, ‖w-v‖ < ε ∧ L w = L v := by
  let i := (reconstruction dom.curl_bijective).toContinuousLinearMap.comp (TestSpace Ω).subtypeL
  have hi : DenseRange i := dense_reconstruction _ (TestSpace Ω) (testSpace_dense dom.isOpen)
  refine match_of_late i hi id isometry_id (comparison dom) (before P ν x F) _
    ?_ L hu v ε hε
  intro K hK η hη
  obtain ⟨S,hS,_,hdiag⟩ := FreeControl.lemma_A_1_iii dom hν hT.le hf
  obtain ⟨δ,hδ,hd⟩ := hdiag (i '' K) (hK.image i.continuous) η hη
  refine ⟨δ,hδ,?_⟩
  intro b hb hb'
  obtain ⟨A,hA⟩ := FreeControl.lemma_3_2_i dom hν hf hb.1.le hb.2 le_rfl
  refine ⟨A,?_,?_⟩
  · intro z hz
    obtain ⟨e,he⟩ := (Link.positive hb.2).mp (hS b T hb.1.le hb.2.le le_rfl (i z))
    have ha : A (comparison dom b z) = S T b (i z) :=
      val_injective dom.isOpen (((hA (comparison dom b z)).2 e).trans he.symm)
    rw [ha]
    exact hd b T hb.1.le hb.2.le le_rfl hb' _ ⟨z,hz,rfl⟩
  · intro z hz
    obtain ⟨e,he⟩ := (hA z).1
    exact ⟨A z,continue_run hν hf hb hz e he,rfl⟩

end Planar.Approximation.Bounded
