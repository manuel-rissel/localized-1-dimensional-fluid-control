module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalActuatorCoefficients
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth coefficients supported in the open time interval

First cut the coefficients off on shrinking neighbourhoods of the switches
and of the endpoints. Uniform smooth approximation then preserves the
support restriction, and dominated convergence gives convergence in L².
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TimeDensity

open Set Filter MeasureTheory FlowAnalysis PhysicalActuatorCoefficients
open scoped Topology

variable {N : ℕ} {T : ℝ} {S : Finset ℝ} {c : ℝ → Fin N → ℝ}

private def good (T : ℝ) (S : Finset ℝ) := Ioo 0 T \ (S : Set ℝ)

private theorem cutoff_approx (hc : IsAdmissible T S c) (B : ℝ)
    (hb : ∀ t, ‖c t‖ ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ → Fin N → ℝ, ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
      (∀ t, ‖d t‖ ≤ B + ε) ∧
      ∀ t, 2 * ε ≤ Metric.infDist t (good T S)ᶜ → dist (d t) (c t) < ε := by
  let r : ℝ → ℝ := fun t => Metric.infDist t (good T S)ᶜ
  have hr : Continuous r := Metric.continuous_infDist_pt _
  let χ : ℝ → ℝ := fun t => min 1 (max 0 ((r t - ε) / ε))
  have hχ : Continuous χ := by unfold χ; fun_prop
  let f := fun t => χ t • c t
  have hz : ∀ t, r t < ε → f t = 0 := by
    intro t ht
    have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hε.le
    simp [f, χ, max_eq_left hle]
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t ∈ good T S
    · exact hχ.continuousAt.smul (hc.2.2.1 t ht.2)
    · have hrt : r t = 0 := Metric.infDist_zero_of_mem ht
      have he : f =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [hr.continuousAt.eventually (gt_mem_nhds
          (show r t < ε by rwa [hrt]))] with x hx
        exact hz x hx
      exact continuousAt_const.congr he.symm
  obtain ⟨d,hd,happrox,hs⟩ := hf.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨d,hd,?_,?_,?_⟩
  · have hclosed : IsClosed {t | ε ≤ r t} := isClosed_le continuous_const hr
    have hsup : tsupport d ⊆ {t | ε ≤ r t} := by
      apply closure_minimal _ hclosed
      intro t ht
      exact le_of_not_gt (fun h => hs ht (hz t h))
    intro t ht
    have hrt : ε ≤ r t := hsup ht
    by_contra hn
    have ht' : t ∉ good T S := fun h => hn h.1
    have hr' : r t = 0 := Metric.infDist_zero_of_mem ht'
    linarith
  · intro t
    have habs : |χ t| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_min (by norm_num) ((show (-1:ℝ) ≤ 0 by norm_num).trans (le_max_left _ _)),
        min_le_left _ _⟩
    have hn : ‖f t‖ ≤ B := by
      rw [show f t = χ t • c t by rfl,norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans (hb t)
    have h := happrox t
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (d t) (f t)]
  · intro t ht
    have h1 : (1:ℝ) ≤ (r t - ε) / ε := by
      change 2*ε ≤ r t at ht
      rw [le_div_iff₀ hε]
      linarith
    have hf' : f t = c t := by
      simp only [f, χ, min_eq_left (h1.trans (le_max_right _ _)), one_smul]
    simpa only [hf'] using happrox t

/-- L² approximation with a uniform bound and no support at either endpoint. -/
theorem exists_smooth (hc : IsAdmissible T S c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ → Fin N → ℝ, ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
      IntegrableOn (fun t => ‖d t - c t‖ ^ 2) (Icc 0 T) ∧
      (∫ t in Icc 0 T, ‖d t - c t‖ ^ 2) < δ := by
  obtain ⟨B,hB,hb⟩ := hc.2.1
  have hbc : ∀ t, ‖c t‖ ≤ B := by
    intro t
    exact (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by simpa using hb t i)
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by unfold ε; positivity
  have htend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose d hd hs hb' happrox using fun n => cutoff_approx hc B hbc (ε n) (hε n)
  let F := fun n t => ‖d n t - c t‖ ^ 2
  let μ := volume.restrict (Icc (0:ℝ) T)
  have hmeas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    exact ((continuous_id.pow 2).comp_stronglyMeasurable
      ((hd n).continuous.stronglyMeasurable.sub hc.1).norm).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ (2 * B + 1)^2 := by
    intro n
    apply Eventually.of_forall
    intro t
    have hε' : ε n ≤ 1 := by
      unfold ε
      exact div_le_one_of_le₀ (by simp) (by positivity)
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith [norm_sub_le (d n t) (c t), hb' n t, hbc t]
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T)),
      S.finite_toSet.countable.ae_notMem μ, (countable_singleton (0:ℝ)).ae_notMem μ,
      (countable_singleton T).ae_notMem μ] with t ht hS h0 hT
    have hgood : t ∈ good T S :=
      ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hT⟩, hS⟩
    have hopen : IsOpen (good T S) := isOpen_Ioo.sdiff S.finite_toSet.isClosed
    have hne : (good T S)ᶜ.Nonempty := ⟨0, fun h => lt_irrefl _ h.1.1⟩
    have hr := (hopen.isClosed_compl.notMem_iff_infDist_pos hne).mp
      (show t ∉ (good T S)ᶜ from fun h => h hgood)
    have hn : Tendsto (fun n => ‖d n t - c t‖) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ htend
      filter_upwards [htend.eventually (gt_mem_nhds (show 0 < Metric.infDist t
        (good T S)ᶜ / 2 by positivity))] with n h
      simpa only [dist_eq_norm] using (happrox n t (by linarith)).le
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hn.pow 2
  have hbi : Integrable (fun _ : ℝ => (2 * B + 1)^2) μ := by
    unfold μ
    exact integrable_const _
  have hconv := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => 0)
    (fun _ => (2 * B + 1)^2) hmeas hbi hbound hlim
  rw [integral_zero] at hconv
  obtain ⟨n,hn⟩ := (hconv.eventually (gt_mem_nhds hδ)).exists
  exact ⟨d n,hd n,hs n,hbi.mono' (hmeas n) (hbound n),hn⟩

end ControlFoundations.TimeDensity
