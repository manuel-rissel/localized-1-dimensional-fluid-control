module

public import Mathlib.Tactic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Localized wall tests for Section 6.2

A diffuse measure of full support gives infinitely many points in every
nonempty open wall patch. Interpolation at finitely many of these points
constructs continuous functions vanishing off the patch. Full support
preserves independence on passage to square-integrable equivalence classes.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory

/-- Every nonempty open wall patch carries arbitrarily many independent
square-integrable tests supported there up to a null set. -/
theorem arc_tests {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] [NullSingletonClass μ] [μ.IsOpenPosMeasure]
    {U : Set S} (ho : IsOpen U) (hn : U.Nonempty) (n : ℕ) :
    ∃ J : (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 2 μ, Function.Injective J ∧
      ∀ h ∈ J.range, ∀ᵐ x ∂μ, x ∉ U → h x = 0 := by
  classical
  have hi : U.Infinite := fun h => ho.measure_ne_zero μ hn (h.measure_zero μ)
  let e : ℕ ↪ U := hi.natEmbedding U
  let z : Fin n → S := fun i => (e i).val
  have hz (i : Fin n) : z i ∈ U := (e i).property
  have hinj : Function.Injective z :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have basis (i : Fin n) : ∃ f : C(S, ℝ), (∀ x ∉ U, f x = 0) ∧
      f (z i) = 1 ∧ ∀ j, j ≠ i → f (z j) = 0 := by
    let A := z '' ({i}ᶜ : Set (Fin n))
    have hA : IsClosed A := ((Set.toFinite _).image z).isClosed
    have hdis : Disjoint (Uᶜ ∪ A) {z i} := by
      rw [Set.disjoint_singleton_right]
      rintro (hx|⟨j,hj,hji⟩)
      · exact hx (hz i)
      · exact hj (hinj hji)
    obtain ⟨f,hf,hi',_⟩ := exists_continuous_zero_one_of_isClosed
      (ho.isClosed_compl.union hA) isClosed_singleton hdis
    exact ⟨f,fun _ hx => hf (.inl hx),hi' (mem_singleton _),
      fun j hj => hf (.inr ⟨j,hj,rfl⟩)⟩
  choose f hf using basis
  let T : (Fin n → ℝ) →ₗ[ℝ] C(S, ℝ) :=
    { toFun := fun v => ⟨fun x => ∑ i, v i * f i x, by fun_prop⟩
      map_add' := by
        intro u v
        ext x
        simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        ext x
        simp [Finset.mul_sum,mul_assoc] }
  have he (v : Fin n → ℝ) (j : Fin n) : T v (z j) = v j := by
    change (∑ i, v i * f i (z j)) = v j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),(hf j).2.1,mul_one]
    intro i _ hij
    rw [(hf i).2.2 j (Ne.symm hij),mul_zero]
  have ht : Function.Injective T := by
    intro u v huv
    funext j
    rw [← he u j,← he v j,huv]
  refine ⟨(ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp T,
    (ContinuousMap.toLp_injective μ).comp ht,?_⟩
  rintro _ ⟨v,rfl⟩
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (T v)] with x hx
  intro hu
  change ContinuousMap.toLp 2 μ ℝ (T v) x = 0
  rw [hx]
  change (∑ i, v i * f i x) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [(hf i).1 x hu,mul_zero]

end Planar.Interior
