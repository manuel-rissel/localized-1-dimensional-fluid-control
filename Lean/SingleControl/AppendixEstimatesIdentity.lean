module
public import SingleControl.AppendixEstimatesConvergence

/-! Passage to the limit in the Hilbert-triple energy identity. -/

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
open PDE.Analysis.Variational
variable [CompleteSpace X]

theorem pair_limit (q : Lp D 2 μ) (u : Lp X 2 μ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun n => ∫ r in s..t, q r (regular T n (regular T n (u r)))) atTop
      (𝓝 (∫ r in s..t, q r (u r))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun n => 2 * ∫ r in Icc a b, error T q u n r) atTop (𝓝 0) :=
    by simpa using (error_limit T q u).const_mul 2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  have hi : IntegrableOn (fun r => q r (regular T n (regular T n (u r)))) (Icc a b) :=
    pairing_integrable q u ((regular T n).comp (regular T n))
  have hj : IntegrableOn (fun r => q r (u r)) (Icc a b) :=
    pairing_integrable q u (ContinuousLinearMap.id ℝ X)
  rw [← intervalIntegral.integral_sub (int_between hi hs ht) (int_between hj hs ht),
    ← integral_const_mul]
  exact norm_between (hi.sub hj) ((error_integrable T q u n).const_mul 2)
    (one_error T q u n) hs ht

theorem identity (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t)) {v : ℝ → Y}
    (hv : TendstoUniformlyOn (z T q c) v atTop (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖v t‖^2 - ‖v s‖^2 = 2 * ∫ r in s..t, q r (u r) := by
  have hh := ((hv.tendsto_at ht).norm.pow 2).sub ((hv.tendsto_at hs).norm.pow 2)
  have hi := (pair_limit T q u hs ht).const_mul 2
  exact tendsto_nhds_unique hh (hi.congr' (Eventually.of_forall
    fun n => (z_energy T q c he hs ht n).symm))

omit [CompleteSpace X] [InnerProductSpace ℝ Y] in
theorem ac_energy (hab : a < b) {q : Lp D 2 μ} {u : Lp X 2 μ} {v : ℝ → Y}
    (h : ∀ t ∈ Icc a b, ‖v t‖^2 - ‖v a‖^2 = 2 * ∫ r in a..t, q r (u r)) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖^2) a b ∧
      ∀ᵐ t ∂μ, HasDerivAt (fun r => ‖v r‖^2) (2 * q t (u t)) t := by
  have hi : IntegrableOn (fun r => q r (u r)) (Icc a b) :=
    pairing_integrable q u (ContinuousLinearMap.id ℝ X)
  have he : EqOn (fun t => 2 * (∫ r in a..t, q r (u r)) + ‖v a‖^2)
      (fun t => ‖v t‖^2) (Icc a b) := fun t ht => (sub_eq_iff_eq_add.mp (h t ht)).symm
  refine ⟨?_,?_⟩
  · have hc := ((ac_integral hab.le hi).const_mul 2).add
      (LipschitzWith.const (‖v a‖^2)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.congr (by rw [uIcc_of_le hab.le]; exact he)
  · have hh := IntervalIntegrable.ae_hasDerivAt_integral
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hi)
    rw [uIcc_of_le hab.le] at hh
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem,ae_restrict_of_ae hh] with t ht h'
    have hd := ((h' (Ioo_subset_Icc_self ht) a (left_mem_Icc.mpr hab.le)).const_mul 2).add_const
      (‖v a‖^2)
    exact hd.congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

theorem hilbert_triple [CompleteSpace Y] (hab : a < b) (u : Lp X 2 μ) (q : Lp D 2 μ)
    (h : WeakDerivative T u q) :
    ∃ v : ℝ → Y, ContinuousOn v (Icc a b) ∧ (∀ᵐ t ∂μ, v t = T.inclusion (u t)) ∧
      AbsolutelyContinuousOnInterval (fun t => ‖v t‖^2) a b ∧
      (∀ᵐ t ∂μ, HasDerivAt (fun r => ‖v r‖^2) (2 * q t (u t)) t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖v t‖^2 - ‖v s‖^2 = 2 * ∫ r in s..t, q r (u r) := by
  obtain ⟨c,he⟩ := initial T hab h
  obtain ⟨v,hv,hi,hu⟩ := representative T hab q c he
  have ha := ac_energy (q := q) (u := u) (v := v) hab
    (fun _ ht => identity T q c he hu (left_mem_Icc.mpr hab.le) ht)
  exact ⟨v,hv,hi,ha.1,ha.2,fun _ hs _ ht => identity T q c he hu hs ht⟩

omit [CompleteSpace X] in
theorem sup_bound (hab : a < b) (u : Lp X 2 μ) (q : Lp D 2 μ)
    {v : ℝ → Y} (hv : ∀ᵐ t ∂μ, v t = T.inclusion (u t))
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖v t‖^2 - ‖v s‖^2 = 2 * ∫ r in s..t, q r (u r))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t‖^2 ≤ (b-a)⁻¹ * ‖T.inclusion.compLp u‖^2 + 2 * ‖q‖ * ‖u‖ := by
  have h₁ : ∀ᵐ t ∂μ, v t = (T.inclusion.compLp u) t := by
    filter_upwards [hv,T.inclusion.coeFn_compLp u] with t hv' ht'
    exact hv'.trans ht'.symm
  obtain ⟨s,hs,he,hbound⟩ := sampling (le_refl ‖T.inclusion.compLp u‖) (Set.Subset.refl _) hab h₁
  rw [← he] at hbound
  have hi : IntegrableOn (fun r => q r (u r)) (Icc a b) :=
    pairing_integrable q u (ContinuousLinearMap.id ℝ X)
  have h₂ := (norm_between hi ((Lp.memLp q).norm.integrable_mul (Lp.memLp u).norm)
    (fun r => (q r).le_opNorm _) hs ht).trans (holder q u)
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [Real.sq_sqrt (by have := sub_pos.mpr hab; positivity)] at h₃
  rw [Real.norm_eq_abs] at h₂
  linarith only [h₃,(le_abs_self _).trans h₂,h s hs t ht]

end SingleControl.AppendixEstimates
