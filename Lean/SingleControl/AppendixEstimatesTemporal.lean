module
public import SingleControl.AppendixEstimatesMesh

/-! Strong L² compactness with jumps, assuming a compact sample set on each fixed scale. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {ι : Type*}
local notation "μ" => volume.restrict (Icc a b)

def Samples (a b : ℝ) (v : ι → ℝ → E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : Set E, IsCompact K ∧
    ∀ i x y, a ≤ x → y ≤ b → y-x = δ → ∃ t ∈ Icc x y, v i t ∈ K

theorem compact_of_samples (hab : a < b) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (F : ι → Lp E 2 μ) (v : ι → ℝ → E) (he : ∀ i, F i =ᵐ[μ] v i)
    (hb : ∀ i, ∀ᵐ t ∂μ, ‖v i t‖ ≤ M)
    (hvar : ∀ i, Variation a b V (v i)) (hs : Samples a b v) :
    IsCompact (closure (range F)) := by
  classical
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N,δ,η,hN,hd,hη,hsmall⟩ := mesh hab (by positivity : 0 ≤ 2*M) hv hε
  obtain ⟨K,hK,hk⟩ := hs δ hd
  choose s hg hsample using fun i (k : Fin N) =>
    hk i _ _ (grid_in hN hd.le k.isLt.le).1 (grid_in hN hd.le k.isLt).2
      (grid_succ a δ k.val)
  let x (i : ι) (k : Fin N) := v i (s i k)
  have hsub : range x ⊆ {p : Fin N → E | ∀ k, p k ∈ K} := by
    rintro _ ⟨i,rfl⟩ k
    exact hsample i k
  have hc := (isCompact_pi_infinite (fun _ : Fin N => hK)).totallyBounded.subset hsub
  obtain ⟨R,hR,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded hc η hη
  have := hfin.fintype
  choose r hr using fun y : R => (show ∃ m, x m = y.val from hR y.property)
  refine ⟨range (fun y : R => F (r y)),finite_range _,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcov (mem_range_self i))
  obtain ⟨hy',hdist⟩ := mem_iUnion.mp hy
  let z : R := ⟨y,hy'⟩
  let j := r z
  have hd' : dist (x i) (x j) < η := by rw [show x j = y from hr z]; exact hdist
  refine mem_iUnion.mpr ⟨F j,mem_iUnion.mpr ⟨mem_range_self z,Metric.mem_ball.mpr ?_⟩⟩
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hε.le,Lp.norm_sq_eq_integral_norm_sq]
  refine lt_of_le_of_lt (grid_bound hN hd.le (hvar i) (hvar j) ?_ (by positivity)
    ((Lp.memLp (F i-F j)).integrable_norm_pow (by norm_num)) ?_) hsmall
  · filter_upwards [Lp.coeFn_sub (F i) (F j),he i,he j,hb i,hb j] with t ht hi hj h₁ h₂
    rw [ht,Pi.sub_apply,hi,hj,dist_eq_norm,pow_two,two_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
      (norm_nonneg _)
  · exact fun k => ⟨s i k,hg i k,s j k,hg j k,(dist_le_pi_dist (x i) (x j) k).trans hd'.le⟩

end SingleControl.AppendixEstimates
