module
public import SingleControl.AppendixEstimatesInterpolation

/-! Compactness in the pivot with jumps in the dual. An L² energy-space
bound already gives all needed compact sample sets. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
local notation "μ" => volume.restrict (Icc a b)
local notation "D" => StrongDual ℝ X
variable {ι : Type*}

theorem transfer {E F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace F]
    {x : ι → E} {y : ι → F} (hc : IsCompact (closure (range x)))
    (hB : 0 ≤ B) (h : ∀ i j, dist (y i) (y j)^2 ≤ B * dist (x i) (x j)) :
    IsCompact (closure (range y)) := by
  classical
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let η := ε^2/(B+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,hR,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hc.totallyBounded.subset (subset_closure (s := range x))) η hη
  have := hfin.fintype
  choose r hr using fun z : R => (show ∃ i, x i = z.val from hR z.property)
  refine ⟨range (fun z : R => y (r z)),finite_range _,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hcov (mem_range_self i))
  obtain ⟨hw',hd⟩ := mem_iUnion.mp hw
  let z : R := ⟨w,hw'⟩
  have hd' : dist (x i) (x (r z)) < η := by rw [hr]; exact hd
  refine mem_iUnion.mpr ⟨y (r z),mem_iUnion.mpr ⟨mem_range_self z,Metric.mem_ball.mpr ?_⟩⟩
  rw [← sq_lt_sq₀ dist_nonneg hε.le]
  refine (h i (r z)).trans_lt ((mul_le_mul_of_nonneg_left hd'.le hB).trans_lt ?_)
  have he : η*(B+1) = ε^2 := div_mul_cancel₀ _ (by positivity)
  linarith

theorem compact_variation [CompleteSpace Y] (hc : IsCompactOperator T.inclusion)
    (hab : a < b) (hB : 0 ≤ B) (hv : 0 ≤ V) (u : ι → Lp X 2 μ)
    (hb : ∀ i, ‖u i‖ ≤ B) {v : ι → ℝ → D}
    (he : ∀ i, ∀ᵐ t ∂μ, v i t = T.energyToDual (u i t))
    (hvar : ∀ i, Variation a b V (v i)) :
    IsCompact (closure (range (fun i => T.inclusion.compLp (u i)))) := by
  have h : IsCompactOperator T.energyToDual := hc.clm_comp T.pivotToDual
  refine transfer (BV_compact h hab hv u hb he hvar) (show 0 ≤ B+B by positivity) ?_
  intro i j
  change dist ((T.inclusion.compLpL 2 μ) (u i)) ((T.inclusion.compLpL 2 μ) (u j)) ^ 2 ≤ _
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact (interpolation T (u i-u j)).trans (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (hb i) (hb j))) (norm_nonneg _))

theorem compact_with_jumps [CompleteSpace Y] (hc : IsCompactOperator T.inclusion)
    (hab : a < b) (hB : 0 ≤ B) (hv : 0 ≤ V) (u : ι → Lp X 2 μ)
    (hb : ∀ i, ‖u i‖ ≤ B) {v : ι → ℝ → D}
    (he : ∀ i, ∀ᵐ t ∂μ, v i t = T.energyToDual (u i t))
    (hvar : ∀ i, BoundedVariationOn (v i) (Icc a b))
    (hbound : ∀ i, (eVariationOn (v i) (Icc a b)).toReal ≤ V) :
    IsCompact (closure (range (fun i => T.inclusion.compLp (u i)))) :=
  compact_variation T hc hab hB hv u hb he (fun i => variation_of_bv (hvar i) (hbound i))

end SingleControl.AppendixEstimates
