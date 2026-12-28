module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceCauchy

/-!
# Uniform smallness of the high-order forcing on moving time intervals

A finite initial portion of a Cauchy sequence controls every term up to
a small integral error. Only this finite portion needs a pointwise bound.
The estimates also apply after the change to fast time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceDensity

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference
open CanonicalLinearizedProjection (Family)

attribute [local irreducible] TorusSobolev.HasOrder

variable {T : ℝ} {m : ℕ} {F : ℕ → Family}

private theorem norm_sq_estimate {X : Type*} [NormedAddCommGroup X] (x y : X) :
    ‖x‖ ^ 2 ≤ 2 * ‖x-y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h',sq_nonneg (‖x-y‖ - ‖y‖)]

theorem uniform_short_continuous {X : Type*} [NormedAddCommGroup X]
    {g : ℕ → ℝ → X} (hg : ∀ n, Continuous (g n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, ‖g n s - g k s‖ ^ 2) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → b ≤ T → a ≤ b → b-a < δ →
      (∫ s in Icc a b, ‖g n s‖ ^ 2) < ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨N,hN⟩ := hc _ he
  choose M hM using fun i : Fin (N+1) =>
    (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (hg i).continuousOn
  obtain ⟨A,hA⟩ := (finite_range M).bddAbove
  let B := A^2 + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨ε/4/B,div_pos he hB,?_⟩
  intro n a b ha hb hab hd
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  let k := min n N
  have hk : k ≤ N := min_le_right n N
  have hbnd : ∀ s ∈ Icc a b, ‖g k s‖ ^ 2 ≤ B := by
    intro s hs
    let i : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have h : ‖g k s‖ ≤ A := (hM i s (hsub hs)).trans (hA (mem_range_self i))
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_add_of_nonneg_right zero_le_one)
  have hsmall : (∫ s in Icc a b, ‖g k s‖ ^ 2) < ε/4 := by
    refine lt_of_le_of_lt (setIntegral_mono_on ((hg k).norm.pow 2).integrableOn_Icc
      ((continuous_const (y := B)).integrableOn_Icc) measurableSet_Icc hbnd) ?_
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]
    exact (lt_div_iff₀ hB).mp hd
  have hdif := ((hg n).sub (hg k)).norm.pow 2
  have herr : (∫ s in Icc a b, ‖g n s - g k s‖ ^ 2) < ε/4 := by
    rcases le_total n N with hn | hn
    · simpa only [k,min_eq_left hn,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
        integral_zero] using he
    · have hk' : N ≤ k := le_min hn le_rfl
      exact lt_of_le_of_lt (setIntegral_mono_set hdif.integrableOn_Icc
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub))
        (hN n hn k hk')
  have hi := hdif.integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hj := ((hg k).norm.pow 2).integrableOn_Icc (μ := volume) (a := a) (b := b)
  refine lt_of_le_of_lt (integral_mono ((hg n).norm.pow 2).integrableOn_Icc
    ((hi.const_mul 2).add (hj.const_mul 2)) (fun s => norm_sq_estimate (g n s) (g k s))) ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul]
  change 2 * (∫ s in Icc a b, ‖g n s - g k s‖ ^ 2) + 2 * (∫ s in Icc a b, ‖g k s‖ ^ 2) < ε
  linarith only [hsmall,herr]

theorem uniform_short
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, ‖realize m (field (F n) s) - realize m (field (F k) s)‖ ^ 2) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → b ≤ T → a ≤ b → b-a < δ →
      (∫ s in Icc a b, ‖realize m (field (F n) s)‖ ^ 2) < ε :=
  uniform_short_continuous (fun n => (field_contDiff (F n) m).continuous) hc ε hε

theorem uniform_scaled
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, ‖realize m (field (F n) s) - realize m (field (F k) s)‖ ^ 2) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∀ a d : ℝ, 0 ≤ a → a+d ≤ T → 0 < d → d < δ →
      (∫ s in Icc (0:ℝ) 1, ‖d • realize m (field (F n) (a+d*s))‖ ^ 2) < d * ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_short hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro n a d ha hb hd hd'
  have had := le_add_of_nonneg_right hd.le (a := a)
  have he := ForceBochner.scaled_integral (fun t => ‖realize m (field (F n) t)‖ ^ 2) a d
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le had,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hd,mul_pow]
  rw [he]
  exact mul_lt_mul_of_pos_left (h n a (a+d) ha hb had (by rwa [add_sub_cancel_left])) hd

end ControlFoundations.ForceDensity
