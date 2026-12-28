module
public import Boundary.ScalarTests
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Passage from modal energy bounds to the Dirichlet graph

The unweighted bound gives a scalar at each time by the Hilbert basis
isometry. Each weighted square is nonnegative, so the bound on the
integrated partial sums yields an integrable majorant for the Dirichlet
energy. The gradient series then converges almost everywhere.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {Ω : Set Plane} {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The sum in L¹ bounds every finite partial sum almost everywhere. -/
private theorem energy_majorant {ι : Type} [Countable ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) τ) (hn : ∀ i t, 0 ≤ f i t) (B : ℝ)
    (hB : ∀ s : Finset ι, (∫ t in Icc (0:ℝ) T, ∑ i ∈ s, f i t) ≤ B) :
    ∃ E : ℝ → ℝ, Integrable E τ ∧ ∀ᵐ t ∂τ, ∀ s : Finset ι, (∑ i ∈ s, f i t) ≤ E t := by
  let u := fun i => (hf i).toL1 (f i)
  have hu (i : ι) : u i =ᵐ[τ] f i := (hf i).coeFn_toL1
  have he (i : ι) : ‖u i‖ = ∫ t in Icc 0 T, f i t := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hu i] with t ht
    rw [ht,Real.norm_of_nonneg (hn i t)]
  have hs : Summable (fun i => ‖u i‖) := by
    apply summable_of_sum_le (c := B) (fun _ => norm_nonneg _)
    intro s
    simp only [he,← integral_finsetSum s (fun i _ => hf i)]
    exact hB s
  let U := ∑' i, u i
  refine ⟨U,(Lp.memLp U).integrable le_rfl,?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs),
    ae_all_iff.mpr hu] with t ht hut
  have ht' : HasSum (fun i => f i t) (U t) := ht.congr_fun (fun i => (hut i).symm)
  exact fun s => (ht'.summable.sum_le_tsum s (fun i _ => hn i t)).trans_eq ht'.tsum_eq

theorem heat_limit (m : DirichletModes Ω) (c : m.ι → ℝ → ℝ) (B : ℝ)
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 T))
    (hb : ∀ (s : Finset m.ι) t, t ∈ Icc 0 T → (∑ i ∈ s, (c i t)^2) ≤ B)
    (hg : ∀ s : Finset m.ι, (∫ r in Icc (0:ℝ) T, ∑ i ∈ s, m.l i * (c i r)^2) ≤ B) :
    ∃ (w : ℝ → Scalar Ω) (G : ℝ → H Ω), MemLp G 2 τ ∧
      (∀ᵐ t ∂τ, DirichletGraph (w t) (G t)) ∧ ∀ i, ∀ᵐ t ∂τ, ⟪m.e i,w t⟫_ℝ = c i t := by
  have : Countable m.ι := m.countable
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ z : Scalar Ω, ∀ i, ⟪m.e i,z⟫_ℝ = c i t := by
    have hm : Memℓp (fun i => c i t) 2 := by
      apply memℓp_gen' (C := B)
      intro s
      simpa [Real.rpow_two,Real.norm_eq_abs] using hb s t ht
    refine ⟨m.e.repr.symm ⟨fun i => c i t,hm⟩,fun i => ?_⟩
    rw [← m.e.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  choose! w hw using hw
  obtain ⟨E,hE,he⟩ := energy_majorant (T := T) (fun i t => m.l i * (c i t)^2)
    (fun i => ((hc i).pow 2).integrableOn_Icc.const_mul (m.l i))
    (fun i _ => mul_nonneg (m.pos i).le (sq_nonneg _)) B hg
  let G := fun t => ∑' i, c i t • m.G i
  have hG : ∀ᵐ t ∂τ, DirichletGraph (w t) (G t) ∧ ‖G t‖^2 ≤ E t ∧
      HasSum (fun i => c i t • m.G i) (G t) := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t h ht
    simp_rw [← hw t ht] at h
    obtain ⟨g,hg',hb',hs⟩ := m.graph_of_weighted_bound h
    simp_rw [hw t ht] at hs
    rw [show G t = g from hs.tsum_eq]
    exact ⟨hg',hb',hs⟩
  have hm : AEStronglyMeasurable G τ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset m.ι))
      (f := fun s t => ∑ i ∈ s, c i t • m.G i)
    · intro s
      exact (continuousOn_finsetSum s (fun i _ => (hc i).smul continuousOn_const)).aestronglyMeasurable
        measurableSet_Icc
    · filter_upwards [hG] with t ht using ht.2.2
  refine ⟨w,G,(memLp_two_iff_integrable_sq_norm hm).mpr ?_,hG.mono (fun _ h => h.1),
    fun i => ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => hw t ht i)⟩
  refine hE.mono' (hm.norm.pow 2) ?_
  filter_upwards [hG] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ht.2.1

end LocalizedBoundary
