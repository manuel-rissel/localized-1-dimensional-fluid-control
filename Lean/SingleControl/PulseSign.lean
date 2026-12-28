module
public import SingleControl.PulseHigher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar cell lemma

Smoothness of the first moment and exponentially weighted estimates of
all parameter derivatives of both the solution and its normal derivative.
The sign and cancellation are obtained from the entropy identity.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Real Difference
variable {b : ℝ → ℝ} (c : ∀ r, Cell b r)

namespace Difference

lemma point_bounds (hsm : ContDiff ℝ (⊤ : ℕ∞) b)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    allBounds (fun r => (c r).H t z) ∧ allBounds (fun r => (c r).Hz t z) := by
  constructor
  · intro n R hR
    obtain ⟨C,hC,he⟩ := bounds c hsm n hR
    exact ⟨C*exp (-z),by positivity,(he t ht z hz).1⟩
  · intro n R hR
    obtain ⟨C,hC,he⟩ := bounds c hsm n hR
    exact ⟨C*exp (-z),by positivity,(he t ht z hz).2⟩

lemma integral_iter (l : List ℝ) (r : ℝ) :
    IntegrableOn (fun z => z * U c l r 1 z) (Ioi (0:ℝ)) ∧
    iter l (fun q => (c q).moment) r = ∫ z in Ioi (0:ℝ), z * U c l r 1 z := by
  induction l generalizing r with
  | nil => exact ⟨(c r).moment_integrable,rfl⟩
  | cons h l ih =>
    obtain ⟨hi,he⟩ := ih (r+h)
    obtain ⟨hi',he'⟩ := ih r
    have eq : (fun z => z * U c (h::l) r 1 z) =
        fun z => (z * U c l (r+h) 1 z - z * U c l r 1 z)/h := by
      funext z
      change z * ((U c l (r+h) 1 z - U c l r 1 z)/h) = _
      ring
    rw [eq]
    refine ⟨(hi.sub hi').div_const _,?_⟩
    rw [iter,delta,he,he',integral_div,integral_sub hi hi']

lemma moment_bounds (hsm : ContDiff ℝ (⊤ : ℕ∞) b) :
    allBounds (fun r => (c r).moment) := by
  intro n R hR
  obtain ⟨C,hC,he⟩ := bounds c hsm n hR
  have hi : IntegrableOn (fun z : ℝ => z * exp (-z)) (Ioi (0:ℝ)) := by
    simpa using (integrableOn_rpow_mul_exp_neg_rpow (s := (1:ℝ)) (p := (1:ℝ))
      (by norm_num) zero_lt_one)
  refine ⟨∫ z in Ioi (0:ℝ), C * (z * exp (-z)),
    setIntegral_nonneg measurableSet_Ioi (fun z hz =>
      mul_nonneg hC (mul_nonneg hz.out.le (exp_pos _).le)),?_⟩
  intro l hl hs r hr
  rw [(integral_iter c l r).2,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hz.out,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((he 1 ⟨zero_le_one,le_rfl⟩ z hz.out.le).1 l hl hs r hr) hz.out.le

end Difference

theorem Cell.smooth_moment (hsm : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r => (c r).moment) :=
  (moment_bounds c hsm).smooth

theorem Cell.smooth_parameter (hsm : ContDiff ℝ (⊤ : ℕ∞) b)
    {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r => (c r).H t z) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun r => (c r).Hz t z) :=
  ⟨(point_bounds c hsm ht hz).1.smooth,(point_bounds c hsm ht hz).2.smooth⟩

theorem Cell.parameter_derivatives (hsm : ContDiff ℝ (⊤ : ℕ∞) b)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |iteratedDeriv n (fun q => (c q).H t z) r| ≤ C * exp (-z) ∧
      |iteratedDeriv n (fun q => (c q).Hz t z) r| ≤ C * exp (-z) := by
  obtain ⟨C,hC,he⟩ := bounds c hsm n hR
  refine ⟨C,hC,fun r hr t ht z hz => ?_⟩
  obtain ⟨hf,hg⟩ := point_bounds c hsm ht hz
  exact ⟨(he t ht z hz).1.iterated hf hr,(he t ht z hz).2.iterated hg hr⟩

/-- The full conclusion of the scalar cell lemma, for an arbitrary
smooth compactly supported pulse with zero integral. -/
theorem Shape.cell_sign (hb : Shape b) :
    ContDiff ℝ (⊤ : ℕ∞) hb.M ∧ hb.M 0 = 0 ∧
    (b ≠ 0 → ∀ r : ℝ, r ≠ 0 → r * hb.M r < 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      ContDiff ℝ (⊤ : ℕ∞) (fun r => (hb.cells r).H t z) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun r => (hb.cells r).Hz t z)) ∧
    (∀ n : ℕ, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |iteratedDeriv n (fun q => (hb.cells q).H t z) r| ≤ C * exp (-z) ∧
      |iteratedDeriv n (fun q => (hb.cells q).Hz t z) r| ≤ C * exp (-z)) :=
  ⟨Cell.smooth_moment hb.cells hb.smooth,hb.M_zero,
    fun hne _ hr => hb.M_sign hne hr,fun _ ht _ hz => Cell.smooth_parameter hb.cells hb.smooth ht hz,
    fun n _ hR => Cell.parameter_derivatives hb.cells hb.smooth n hR⟩

end SingleControl.Pulse
