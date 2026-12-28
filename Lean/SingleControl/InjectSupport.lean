module
public import SingleControl.InjectCoordinates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common support and smooth parameter dependence of the signal family -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {η ζ : ℝ}


variable {α : E →ₗ[ℝ] (ℝ → ℝ)}

theorem support_common (hs : ∀ y, tsupport (α y) ⊆ Ioo 0 (r^2)) :
    ∃ C : Set ℝ, IsCompact C ∧ C ⊆ Ioo 0 (r^2) ∧ ∀ y, tsupport (α y) ⊆ C := by
  let e := Module.finBasis ℝ E
  let S (i) := tsupport (α (e i))
  have hc : IsCompact (⋃ i, S i) := isCompact_iUnion fun i =>
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((hs (e i)).trans Ioo_subset_Icc_self)
  refine ⟨_,hc,iUnion_subset (fun i => hs (e i)),fun y =>
    closure_minimal ?_ hc.isClosed⟩
  intro x hx
  by_contra he
  apply hx
  have h := congrArg α (e.sum_repr y)
  rw [← h,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : x ∉ tsupport (α (e i)) := fun ht => he (mem_iUnion_of_mem i ht)
  rw [map_smul,Pi.smul_apply,image_eq_zero_of_notMem_tsupport hi,smul_zero]

theorem derivatives_continuous (ha : ∀ y, ContDiff ℝ ∞ (α y)) (k : ℕ) :
    Continuous fun p : E × ℝ => iteratedDeriv k (α p.1) p.2 := by
  let e := Module.finBasis ℝ E
  let V := e.equivFun.toLinearMap
  have hc : Continuous V := V.continuous_of_finiteDimensional
  have h : Continuous (fun p : E × ℝ =>
      ∑ i, V p.1 i * iteratedDeriv k (α (e i)) p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hc.comp continuous_fst)).mul
      (((ha (e i)).continuous_iteratedDeriv k (by simp)).comp continuous_snd)
  refine h.congr fun p => ?_
  let c (i) := e.repr p.1 i
  have he : α p.1 = ∑ i, c i • α (e i) := by
    simpa only [c,map_sum,map_smul] using (congrArg α (e.sum_repr p.1)).symm
  have hs (i) : ContDiff ℝ ∞ (c i • α (e i)) := contDiff_const.smul (ha _)
  rw [he,iteratedDeriv_sum (fun i _ => ((hs i).of_le (by simp)).contDiffAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (iteratedDeriv_const_mul_field (c i) (α (e i))).symm

end SingleControl.Injection
