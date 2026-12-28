module
public import SingleControl.DriftCompareData

/-! # Multipliers from the two drift spaces -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic
open scoped ENNReal

/-- The spatial L² and L⁴ embeddings needed below. -/
theorem change_order {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : X →L[ℝ] Lp E p μ) (h : ∀ u, MemLp ⇑(A u) q μ) :
    ∃ B : X →L[ℝ] Lp E q μ, ∀ u, ⇑(B u) =ᵐ[μ] ⇑(A u) := by
  let f (u : X) := (h u).toLp (A u)
  have he (u : X) : ⇑(f u) =ᵐ[μ] ⇑(A u) := (h u).coeFn_toLp
  let L : X →ₗ[ℝ] Lp E q μ := {
    toFun := f
    map_add' := by
      intro u v
      apply Lp.ext
      refine (he _).trans ?_
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (((he u).symm.add (he v).symm).trans
        (Lp.coeFn_add _ _).symm)
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (he _).trans ?_
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans (((he u).symm.const_smul c).trans
        (Lp.coeFn_smul c _).symm) }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) ?_,he⟩
  intro u v w hu hw
  obtain ⟨i,hi,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((A.continuous.tendsto _).comp hu)).exists_seq_tendsto_ae
  obtain ⟨j,hj,hb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hw.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [ha,hb,ae_all_iff.mpr (fun n => he (u n)),he v] with x h₁ h₂ h₃ h₄
  exact (tendsto_nhds_unique h₂ ((h₁.comp hj.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (h₃ (i (j n))).symm))).trans h₄.symm

def value (Ω : Set Plane) : H1 Ω →L[ℝ] H Ω :=
  (coord Ω 0).comp (H1 Ω).subtypeL

theorem first_order (dom : Domain Ω Γ) :
    ∃ M : H1 Ω →L[ℝ] H Ω →L[ℝ] H Ω, ∀ u, Represents (M u) (u.val 0) := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  obtain ⟨P,Q,hP,hQ⟩ := primitive_operator dom
  obtain ⟨A,hA⟩ := change_order P (fun x => (hQ x).memLp)
  obtain ⟨B,hB⟩ := change_order (value Ω) (q := 4) (fun u => (hC.velocity u).mem)
  let := four_pair
  let S : Vec →L[ℝ] ℝ →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let M := ((ContinuousLinearMap.compL ℝ _ _ _).flip A).comp ((S.holderL μ 4 4 2).comp B)
  refine ⟨M,?_⟩
  intro u v P' hg
  filter_upwards [S.coeFn_holder (r := 2) (B u) (A P'),hA P',hB u] with x he ha hb
  exact he.trans (by rw [ha,hb,hP hg]; rfl)

def bounded (Ω : Set Plane) : Lp Vec ⊤ (volume.restrict Ω) →L[ℝ] Scalar Ω →L[ℝ] H Ω :=
  let S : Vec →L[ℝ] ℝ →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  S.holderL (volume.restrict Ω) ⊤ 2 2

theorem bounded_product {u : Lp Vec ⊤ μ} {v : H Ω} (h : ⇑u =ᵐ[μ] ⇑v) (z : Scalar Ω) :
    Product z v (bounded Ω u z) := by
  let S : Vec →L[ℝ] ℝ →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  filter_upwards [S.coeFn_holder (r := 2) u z,h] with x he ha
  exact he.trans (by rw [ha]; rfl)

theorem Regular.mem (dom : Domain Ω Γ) (h : Regular T D) : MemLp D 2 τ := by
  rcases h with ⟨U,hU,hD⟩ | ⟨U,hU,hD⟩
  · exact ((value Ω).comp_memLp' (hU.mono_exponent (show 2 ≤ ⊤ from le_top))).ae_eq hD
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  obtain ⟨A,hA⟩ := change_order (ContinuousLinearMap.id ℝ (Lp Vec ⊤ μ)) (q := 2)
    (fun u => (Lp.memLp u).mono_exponent le_top)
  refine (A.comp_memLp' hU).ae_eq ?_
  filter_upwards [hD] with t ht using Lp.ext ((hA (U t)).trans ht)

end SingleControl.DriftCompare
