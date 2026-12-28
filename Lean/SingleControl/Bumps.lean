module
public import SingleControl.Ages
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth temporal packets approximate the age matrix -/

@[expose] public noncomputable section
namespace SingleControl.Ages
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def width (q : ℕ) : ℝ := 1 / (q+1:ℝ)

theorem width_limit : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def window (q : ℕ) (s : ℝ) : ContDiffBump s :=
  ⟨width q / 2,width q,by unfold width; positivity,half_lt_self (by unfold width; positivity)⟩

def pulse (q : ℕ) (s : ℝ) := (window q s).normed volume

theorem narrow {s : ℝ} {U : Set ℝ} (hu : U ∈ 𝓝 s) :
    ∀ᶠ q in atTop, tsupport (pulse q s) ⊆ U := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [width_limit.eventually (gt_mem_nhds hr)] with q hq
  rw [pulse, ContDiffBump.tsupport_normed_eq]
  exact (closedBall_subset_closedBall hq.le).trans hs

theorem mean_limit {s : ℝ} {f : ℝ → ℝ} (hm : Measurable f) (hc : ContinuousAt f s) :
    Tendsto (fun q => ∫ t : ℝ, pulse q s t * f t) atTop (𝓝 (f s)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hN : {t | dist (f t) (f s) < ε/2} ∈ 𝓝 s :=
    hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos he))
  filter_upwards [narrow hN] with q hq
  let g := pulse q s
  have hg : Integrable g := (window q s).integrable_normed
  have h₁ : (∫ t : ℝ, g t) = 1 := (window q s).integral_normed
  have hb : ∀ᵐ t, ‖g t * (f t - f s)‖ ≤ g t * (ε/2) := by
    refine ae_of_all _ fun t => ?_
    by_cases h : g t = 0
    · simp [h]
    have h' : dist (f t) (f s) < ε/2 := hq (subset_tsupport g h)
    have hp : 0 ≤ g t := (window q s).nonneg_normed t
    rw [norm_mul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (le_of_lt (by rwa [dist_eq_norm] at h')) hp
  have hi : Integrable (fun t => g t * (f t - f s)) :=
    (hg.mul_const (ε/2)).mono' (hg.aestronglyMeasurable.mul
      (hm.sub measurable_const).aestronglyMeasurable) hb
  have hsum : (fun t => pulse q s t * f t) =
      (fun t => g t * (f t - f s) + g t * f s) := by
    ext t
    simp only [g,mul_sub,sub_add_cancel]
  rw [dist_eq_norm,hsum,integral_add hi (hg.mul_const _),integral_mul_const,h₁,one_mul,
    add_sub_cancel_right]
  exact (norm_integral_le_of_norm_le (hg.mul_const (ε/2)) hb).trans_lt
    (by rw [integral_mul_const,h₁,one_mul]; exact half_lt_self he)

variable {n : ℕ} {s C : Fin n → ℝ} {m : ℝ}

def smoothMoments (q : ℕ) (s C : Fin n → ℝ) (m : ℝ) : Mat n :=
  Matrix.of fun k j => C k * m * ∫ t : ℝ, pulse q (s j) t * t ^ ((k.val : ℝ) - 1/2)

theorem smooth_limit (hs : ∀ j, 0 < s j) (C : Fin n → ℝ) (m : ℝ) :
    Tendsto (fun q => smoothMoments q s C m) atTop (𝓝 (moments s C m)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro j
  have hc : ContinuousAt (fun t : ℝ => t ^ ((k.val : ℝ) - 1/2)) (s j) :=
    continuousAt_id.rpow_const (.inl (hs j).ne')
  exact (mean_limit (measurable_id.pow_const _) hc).const_mul (C k * m)

/-- Simultaneous choice of all the unit-mass, nonnegative windows.
Each window can be required to lie in an arbitrary neighbourhood of its
own age. The time interval in the integrals can then be restricted to
(0,1) by support. -/
theorem smooth_choice (hs : ∀ j, s j ∈ Ioo (0:ℝ) 1) (hsep : Function.Injective s)
    (hC : ∀ k, 0 < C k) (hm : m ≠ 0) {U : Fin n → Set ℝ} (hu : ∀ j, U j ∈ 𝓝 (s j)) :
    ∃ q : ℕ, (smoothMoments q s C m).det ≠ 0 ∧ ∀ j,
      ContDiff ℝ ∞ (pulse q (s j)) ∧ HasCompactSupport (pulse q (s j)) ∧
      tsupport (pulse q (s j)) ⊆ U j ∩ Ioo 0 1 ∧
      (∀ t, 0 ≤ pulse q (s j) t) ∧ (∫ t : ℝ, pulse q (s j) t) = 1 := by
  have hp (j) := (hs j).1
  have hd := (continuous_id.matrix_det.tendsto (moments s C m)).comp (smooth_limit hp C m)
  have hz : ∀ᶠ q in atTop, (smoothMoments q s C m).det ≠ 0 :=
    hd.eventually_ne (invertible hp hsep hC hm)
  have hi : ∀ᶠ q in atTop, ∀ j, tsupport (pulse q (s j)) ⊆ U j ∩ Ioo 0 1 :=
    eventually_all.mpr fun j => narrow (inter_mem (hu j) (isOpen_Ioo.mem_nhds (hs j)))
  obtain ⟨q,hq,hq'⟩ := (hz.and hi).exists
  exact ⟨q,hq,fun j => ⟨(window q _).contDiff_normed,(window q _).hasCompactSupport_normed,
    hq' j,(window q _).nonneg_normed,(window q _).integral_normed⟩⟩

end SingleControl.Ages
