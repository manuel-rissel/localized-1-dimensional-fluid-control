module
public import SingleControl.ReadThrough
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common set of smooth sample bounds for compact incoming vorticities -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}


variable {Q : Set (Scalar Ω)}
local notation "μ" => volume.restrict Ω

theorem sample_net (dom : Domain Ω Γ) (hc : IsCompact Q) (he : 0 < ε) :
    ∃ H : Set Plane, IsClosed H ∧ H ⊆ Ω ∧ ∃ M ≥ 0, ∃ L : ℝ, ∀ x ∈ Q,
      ∃ (y : Scalar Ω) (f : Plane → ℝ), ⇑y =ᵐ[μ] f ∧ Sample H f M L ∧ ‖x-y‖ < ε := by
  let U (y : TestSpace Ω) := Metric.ball y.val ε
  have hcov : Q ⊆ ⋃ y, U y := by
    intro x _
    obtain ⟨y,hy⟩ := (testSpace_dense dom.isOpen).exists_dist_lt x he
    exact mem_iUnion.mpr ⟨y,hy⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  let F := representative Ω
  have hf (u : TestSpace Ω) := representative_represents u
  choose C hC using fun u : TestSpace Ω => (hf u).2.1.exists_bound_of_continuous
    (hf u).1.continuous
  choose D hD using fun u : TestSpace Ω => ContDiff.lipschitzWith_of_hasCompactSupport
    (hf u).2.1 (hf u).1 (by simp)
  let H := ⋃ u ∈ s, tsupport (F u)
  let M := ∑ u ∈ s, |C u|
  let L := ∑ u ∈ s, (D u:ℝ)
  refine ⟨H,isClosed_biUnion_finset (fun _ _ => isClosed_tsupport _),?_,M,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _),L,?_⟩
  · exact iUnion₂_subset (fun u _ => (hf u).2.2.1)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs hx)
  change dist x y.val < ε at hxy
  rw [dist_eq_norm] at hxy
  refine ⟨y.val,F y,(hf y).2.2.2.symm,⟨Finset.sum_nonneg (fun u _ => (D u).coe_nonneg),?_⟩,hxy⟩
  intro z
  have hc' : |C y| ≤ M := Finset.single_le_sum (f := fun u => |C u|)
    (fun u _ => abs_nonneg _) hy
  have hd' : (D y:ℝ) ≤ L := Finset.single_le_sum (f := fun u => (D u:ℝ))
    (fun u _ => (D u).coe_nonneg) hy
  refine ⟨?_,fun hz => mem_iUnion₂.mpr ⟨y,hy,subset_tsupport _ hz⟩,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hC y z).trans ((le_abs_self _).trans hc')
  · intro v
    rw [← Real.dist_eq]
    exact ((hD y).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right hd' dist_nonneg)

end SingleControl.Reversal
