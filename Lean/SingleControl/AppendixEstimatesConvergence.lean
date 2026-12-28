module
public import SingleControl.AppendixEstimatesError

/-! Uniform convergence of regularized representatives. -/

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

theorem energy_difference_bound (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (m n : ℕ) :
    dist (z T q c m t) (z T q c n t)^2 ≤ dist (z T q c m s) (z T q c n s)^2 +
      4 * ((∫ r in Icc a b, error T q u m r) + ∫ r in Icc a b, error T q u n r) := by
  let R := regular T m - regular T n
  have hd := norm_between (pairing_integrable q u (R.comp R))
    (((error_integrable T q u m).add (error_integrable T q u n)).const_mul 2)
    (two_error T q u m n) hs ht
  simp only [Pi.add_apply] at hd
  rw [integral_const_mul,integral_add (error_integrable T q u m) (error_integrable T q u n)] at hd
  have hb := (le_abs_self _).trans hd
  simp only [R,ContinuousLinearMap.comp_apply] at hb
  rw [dist_eq_norm,dist_eq_norm]
  linarith only [hb,difference_energy T q c he hs ht m n]

theorem z_uniform (hab : a < b) (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t)) :
    UniformCauchySeqOn (z T q c) atTop (Icc a b) := by
  obtain ⟨s,hs,hs',_⟩ := sampling (le_refl ‖u‖) (Set.Subset.refl _) hab he
  have hc := (z_point T q c hs').cauchySeq
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε/2) (by positivity)
  have hsmall := (error_limit T q u).eventually (gt_mem_nhds (show 0 < ε^2/16 by positivity))
  obtain ⟨K,hK⟩ := eventually_atTop.1 hsmall
  refine ⟨max N K, fun m hm n hn t ht => ?_⟩
  rw [← sq_lt_sq₀ dist_nonneg hε.le]
  refine (energy_difference_bound T q c he hs ht m n).trans_lt ?_
  have hd := pow_lt_pow_left₀ (hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)) dist_nonneg
    (show (2 : ℕ) ≠ 0 by norm_num)
  have h₁ : (∫ r in Icc a b, error T q u m r) < ε^2/16 := hK m (le_of_max_le_right hm)
  have h₂ : (∫ r in Icc a b, error T q u n r) < ε^2/16 := hK n (le_of_max_le_right hn)
  linarith only [hd,h₁,h₂,sq_nonneg ε]

theorem representative [CompleteSpace Y] (hab : a < b) (q : Lp D 2 μ) (c : D) {u : Lp X 2 μ}
    (he : ∀ᵐ t ∂μ, curve q c t = T.energyToDual (u t)) :
    ∃ v : ℝ → Y, ContinuousOn v (Icc a b) ∧
      (∀ᵐ t ∂μ, v t = T.inclusion (u t)) ∧ TendstoUniformlyOn (z T q c) v atTop (Icc a b) := by
  have h := z_uniform T hab q c he
  have hl (t : ℝ) : ∃ y : Y, t ∈ Icc a b → Tendsto (fun n => z T q c n t) atTop (𝓝 y) := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq ht)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose v hv using hl
  have hu := h.tendstoUniformlyOn_of_tendsto hv
  refine ⟨v,hu.continuousOn (Eventually.of_forall (z_continuous T hab.le q c)).frequently,?_,hu⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht he'
  exact tendsto_nhds_unique (hv t ht) (z_point T q c he')

end SingleControl.AppendixEstimates
