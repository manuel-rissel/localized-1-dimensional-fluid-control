module
public import SingleControl.AppendixEstimatesTemporal

/-! Compactness for a compact linear image in the space where variation is controlled. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
local notation "μ" => volume.restrict (Icc a b)

omit [NormedSpace ℝ X] in
theorem sampling {u : Lp X 2 μ} (hu : ‖u‖ ≤ B) {x y : ℝ}
    (hs : Icc x y ⊆ Icc a b) (hxy : x < y)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂μ, P t) :
    ∃ t ∈ Icc x y, P t ∧ ‖u t‖ ≤ √((y-x)⁻¹ * B^2) := by
  let ν := volume.restrict (Icc x y)
  have hn : ν ≠ 0 := by
    rw [show ν = volume.restrict (Icc x y) from rfl, Ne,Measure.restrict_eq_zero,
      Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne'
  have hh : ν ≤ μ := Measure.restrict_mono_set _ hs
  have hg : Integrable (fun t => ‖u t‖^2) μ := (Lp.memLp u).integrable_norm_pow (by norm_num)
  have ho : ∀ᵐ t ∂ν, t ∈ Icc x y ∧ P t :=
    (ae_restrict_mem measurableSet_Icc).and (ae_mono hh hp)
  obtain ⟨t,ht,he⟩ := exists_notMem_null_le_average hn (hg.mono_measure hh) (ae_iff.mp ho)
  have h₁ : t ∈ Icc x y ∧ P t := not_not.mp ht
  refine ⟨t,h₁.1,h₁.2,Real.le_sqrt_of_sq_le (he.trans ?_)⟩
  have hν : ν.real univ = y - x := by
    rw [measureReal_def,show ν = volume.restrict (Icc x y) from rfl,
      Measure.restrict_apply_univ]
    exact Real.volume_real_Icc_of_le hxy.le
  rw [average_eq,hν,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hxy.le))
  refine (integral_mono_measure hh (ae_of_all _ (fun t => sq_nonneg ‖u t‖)) hg).trans ?_
  rw [← Lp.norm_sq_eq_integral_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hu _

theorem compact_samples {L : X →L[ℝ] E} (hl : IsCompactOperator L)
    (u : ι → Lp X 2 μ) (hb : ∀ i, ‖u i‖ ≤ B) {v : ι → ℝ → E}
    (he : ∀ i, ∀ᵐ t ∂μ, v i t = L (u i t)) : Samples a b v := by
  intro δ hd
  obtain ⟨K,hK,hk⟩ := hl.image_closedBall_subset_compact (√(δ⁻¹ * B^2))
  refine ⟨K,hK,fun i x y hx hy h => ?_⟩
  obtain ⟨t,ht,h₁,h₂⟩ := sampling (hb i) (Icc_subset_Icc hx hy) (sub_pos.mp (h.symm ▸ hd)) (he i)
  refine ⟨t,ht,hk ⟨u i t,?_,h₁.symm⟩⟩
  rwa [mem_closedBall,dist_zero_right,← h]

theorem BV_compact [CompleteSpace E] {L : X →L[ℝ] E}
    (hl : IsCompactOperator L) (hab : a < b) (hv : 0 ≤ V) (u : ι → Lp X 2 μ)
    (hb : ∀ i, ‖u i‖ ≤ B) {v : ι → ℝ → E}
    (he : ∀ i, ∀ᵐ t ∂μ, v i t = L (u i t)) (hvar : ∀ i, Variation a b V (v i)) :
    IsCompact (closure (range (fun i => (L.compLpL 2 μ) (u i)))) := by
  have hs := compact_samples hl u hb he
  obtain ⟨K,hK,hk⟩ := hs (b-a) (sub_pos.mpr hab)
  obtain ⟨C,hc⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  refine compact_of_samples hab (show 0 ≤ V + |C| by positivity) hv _ v ?_ ?_ hvar hs
  · intro i
    exact (L.coeFn_compLpL (u i)).trans (Filter.EventuallyEq.symm (he i))
  · intro i
    obtain ⟨s,hs',h⟩ := hk i a b le_rfl le_rfl rfl
    obtain ⟨p,hp,hp'⟩ := hvar i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_le_norm_sub_add (v i t) (v i s)).trans (add_le_add
      (by rw [← dist_eq_norm]; exact (hp.cell le_rfl le_rfl ht hs').trans hp')
      ((hc _ h).trans (le_abs_self _)))

end SingleControl.AppendixEstimates
