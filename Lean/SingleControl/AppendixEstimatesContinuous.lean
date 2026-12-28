module
public import SingleControl.AppendixEstimatesCoefficient

/-! L² compactness for bounded weak time derivatives, with simultaneous
uniform convergence of countably many continuous representatives. -/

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
open scoped BoundedContinuousFunction

theorem compact_without_jumps [CompleteSpace Y] (hc : IsCompactOperator T.inclusion)
    (hab : a < b) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (u : ℕ → Lp X 2 μ) (q : ℕ → Lp D 2 μ) (hu : ∀ i, ‖u i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ M)
    (h : ∀ i, WeakDerivative T (u i) (q i)) (v : ℕ → X) :
    IsCompact (closure (range (fun i => T.inclusion.compLp (u i)))) ∧
    ∃ c : ℕ → D, (∀ i, ∀ᵐ t ∂μ, curve (q i) (c i) t = T.energyToDual (u i t)) ∧
    ∃ (l : Lp Y 2 μ) (g : ℕ → Icc a b →ᵇ ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun i => T.inclusion.compLp (u (σ i))) atTop (𝓝 l) ∧
      ∀ k, TendstoUniformly
        (fun i (t : Icc a b) => curve (q (σ i)) (c (σ i)) t (v k)) (g k) atTop := by
  choose c he using fun i => initial T hab (h i)
  have h₁ := compact_variation T hc hab hB (mul_nonneg (Real.sqrt_nonneg _) hM) u hu
    (v := fun i => curve (q i) (c i)) he (fun i => primitive_variation hab.le _ _ (hq i))
  have h₂ := isCompact_pi_infinite (fun k => coefficient_compact T hab u q c hu hq he (v k))
  let y := fun i => (T.inclusion.compLp (u i),
    fun k => coefficient hab.le (q i) (c i) (v k))
  obtain ⟨⟨l,g⟩,_,σ,hσ,ht⟩ := (h₁.prod h₂).tendsto_subseq (x := y) (fun i =>
    ⟨subset_closure (mem_range_self i),fun k => subset_closure (mem_range_self i)⟩)
  refine ⟨h₁,c,he,l,g,σ,hσ,ht.fst_nhds,fun k => Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ht.snd_nhds k) ε hε] with i hi t
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hi

end SingleControl.AppendixEstimates
