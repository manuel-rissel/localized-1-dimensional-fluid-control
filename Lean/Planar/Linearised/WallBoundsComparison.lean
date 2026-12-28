module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBoundsAtlas

/-! # Comparison of the two Sobolev norms on smooth restrictions -/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace
open FlowAnalysis.PlaneTensorCoordinates (exists_norm_sq_le_coordinate_sq_sum)
open FlowAnalysis.DifferentiatedPullback (jetEnergy)
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

theorem graph_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Smooth) (U : Graph Ω m), Matches v U →
      ‖U‖ ≤ C * ‖jet dom m v‖ := by
  refine ⟨Real.sqrt (Fintype.card (DerivIndex 2 m)),Real.sqrt_nonneg _,?_⟩
  intro v U h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change ‖U.val‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  have he := coordinate_norm dom h a.toList a.toList_length_le
  rw [derivIndexOfList_toList] at he
  rw [he]
  let k := a.toList.length
  let d := fun i => axis (a.toList.get i)
  have hd (i : Fin k) : ‖d i‖ = 1 := by
    unfold d
    rw [← basis_axis,FlowAnalysis.SobolevJetComparison.norm_basis_coordinate]
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ k v.val x d‖ ^ 2) μΩ := (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Plane) ℝ d).continuous.comp
    ((smooth v).continuous_iteratedFDeriv (by simp : (k:ℕ∞ω) ≤ ∞))).norm.pow 2).continuousOn
    |>.integrableOn_compact dom.bounded.isCompact_closure |>.mono_set (subset_closure (s := Ω))
  calc
    _ ≤ ∫ x in Ω, ‖iteratedFDeriv ℝ k v.val x‖ ^ 2 := by
      apply integral_mono hi (jet_integrable dom v k)
      intro x
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [hd,Finset.prod_const_one,mul_one] using
        (iteratedFDeriv ℝ k v.val x).le_opNorm d
    _ ≤ ‖jet dom m v‖ ^ 2 := by
      rw [jet_norm_sq,jetEnergy]
      exact Finset.single_le_sum (f := fun j => ∫ x in Ω, ‖iteratedFDeriv ℝ j v.val x‖ ^ 2)
        (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le a.toList_length_le))

include dom in
private theorem coordinate_le {m j : ℕ} {v : Smooth} {U : Graph Ω m} (h : Matches v U)
    (hj : j ≤ m) (a : Fin j → Fin 2) :
    (∫ x in Ω, ‖iteratedFDeriv ℝ j v.val x (fun i => axis (a i))‖ ^ 2) ≤ ‖U‖ ^ 2 := by
  have hn (α : List (Fin 2)) (hα : α.length ≤ m) :
      (∫ x in Ω, ‖iteratedFDeriv ℝ α.length v.val x (fun i => axis (α.get i))‖ ^ 2) ≤
        ‖U‖ ^ 2 := by
    rw [← coordinate_norm dom h α hα]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le U.val _) 2
  have he (α : List (Fin 2)) (hα : α.length = j)
      (ha : ∀ i : Fin α.length, α.get i = a (Fin.cast hα i)) :
      (∫ x in Ω, ‖iteratedFDeriv ℝ j v.val x (fun i => axis (a i))‖ ^ 2) ≤ ‖U‖ ^ 2 := by
    subst j
    simpa only [ha,Fin.cast_refl,id_eq] using hn α hj
  exact he (List.ofFn a) List.length_ofFn (List.get_ofFn a)

include dom in
private theorem row_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, j ≤ m → ∀ (v : Smooth) (U : Graph Ω m), Matches v U →
      (∫ x in Ω, ‖iteratedFDeriv ℝ j v.val x‖ ^ 2) ≤ C * ‖U‖ ^ 2 := by
  obtain ⟨B,hB,hb⟩ := exists_norm_sq_le_coordinate_sq_sum (V := ℝ) j
  refine ⟨B * (Fintype.card (Fin j → Fin 2) : ℝ),by positivity,?_⟩
  intro m hj v U h
  let E := fun (a : Fin j → Fin 2) (x : Plane) =>
    ‖iteratedFDeriv ℝ j v.val x (fun i => axis (a i))‖ ^ 2
  have hi (a : Fin j → Fin 2) : Integrable (E a) μΩ :=
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ
      (fun i => axis (a i))).continuous.comp
      ((smooth v).continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞))).norm.pow 2).continuousOn
      |>.integrableOn_compact dom.bounded.isCompact_closure |>.mono_set subset_closure
  calc
    _ ≤ ∫ x in Ω, B * ∑ a, E a x := by
      apply integral_mono (jet_integrable dom v j) ((integrable_finsetSum _ (fun a _ => hi a)).const_mul B)
      intro x
      simpa only [basis_axis] using hb (iteratedFDeriv ℝ j v.val x)
    _ = B * ∑ a, ∫ x in Ω, E a x := by
      rw [integral_const_mul,integral_finsetSum _ (fun a _ => hi a)]
    _ ≤ B * ∑ _a : Fin j → Fin 2, ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => coordinate_le dom h hj a)) hB
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem jet_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Smooth) (U : Graph Ω m), Matches v U →
      ‖jet dom m v‖ ≤ C * ‖U‖ := by
  choose D hD hb using row_le dom
  have hn : 0 ≤ ∑ j ∈ Finset.range (m+1), D j := Finset.sum_nonneg (fun j _ => hD j)
  refine ⟨Real.sqrt (∑ j ∈ Finset.range (m+1), D j),Real.sqrt_nonneg _,?_⟩
  intro v U h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hn,jet_norm_sq,jetEnergy,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j hj => hb j m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) v U h)

end Planar.Linearised.Wall.Sobolev
