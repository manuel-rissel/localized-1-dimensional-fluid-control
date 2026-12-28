module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # Poisson brackets of periodic waves in the frozen collar

The angular frequency and the depth exponent are independent after the
first bracket. Both indices are integers. The waves are defined on the
whole lift, so their derivatives at the wall are ordinary derivatives.
-/

@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Complex (I)
open scoped ContDiff

def wave (n q : ℤ) (x D : ℝ) : ℂ := Complex.exp (I * (n : ℂ) * x - (q : ℂ) * D)

def mode (n : ℤ) := wave n |n|

def cBracket (H G : ℝ → ℝ → ℂ) (x D : ℝ) : ℂ :=
  deriv (fun t => H t D) x * deriv (G x) D - deriv (H x) D * deriv (fun t => G t D) x

theorem wave_re (n q : ℤ) (x D : ℝ) :
    (wave n q x D).re = Real.exp (-(q : ℝ) * D) * Real.cos ((n : ℝ) * x) := by
  simp [wave, Complex.exp_re, Complex.mul_re, Complex.mul_im, neg_mul]

theorem wave_im (n q : ℤ) (x D : ℝ) :
    (wave n q x D).im = Real.exp (-(q : ℝ) * D) * Real.sin ((n : ℝ) * x) := by
  simp [wave, Complex.exp_im, Complex.mul_re, Complex.mul_im, neg_mul]

theorem wave_norm (n q : ℤ) (x D : ℝ) :
    ‖wave n q x D‖ = Real.exp (-(q : ℝ) * D) := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im, neg_mul]

theorem wave_periodic (n q : ℤ) (x D : ℝ) :
    wave n q (x + 2 * Real.pi) D = wave n q x D := by
  have h : I * (n : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) - (q : ℂ) * D =
      (I * (n : ℂ) * x - (q : ℂ) * D) + (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    ring
  rw [wave, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

theorem wave_smooth (n q : ℤ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => wave n q z.1 z.2) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).cexp

theorem wave_dx (n q : ℤ) (x D : ℝ) :
    HasDerivAt (fun t => wave n q t D) (I * (n : ℂ) * wave n q x D) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (I * (n : ℂ))).sub_const
    ((q : ℂ) * D)).cexp
  rw [Complex.ofReal_one, mul_one, mul_comm (Complex.exp _)] at h
  exact h

theorem wave_dD (n q : ℤ) (x D : ℝ) :
    HasDerivAt (wave n q x) (-(q : ℂ) * wave n q x D) D := by
  have h := (((hasDerivAt_id' D).ofReal_comp.const_mul (q : ℂ)).const_sub
    (I * (n : ℂ) * x)).cexp
  rw [Complex.ofReal_one, mul_one, mul_comm (Complex.exp _)] at h
  exact h

theorem wave_add (n q m r : ℤ) (x D : ℝ) :
    wave (n + m) (q + r) x D = wave n q x D * wave m r x D := by
  unfold wave
  rw [← Complex.exp_add, Int.cast_add, Int.cast_add]
  congr 1
  ring

theorem cBracket_wave (n q m r : ℤ) :
    cBracket (wave n q) (wave m r) = fun x D =>
      I * ((m : ℂ) * q - (n : ℂ) * r) * wave (n + m) (q + r) x D := by
  funext x D
  rw [cBracket, (wave_dx n q x D).deriv, (wave_dD m r x D).deriv,
    (wave_dD n q x D).deriv, (wave_dx m r x D).deriv, wave_add]
  ring

theorem cBracket_mode (n m : ℤ) :
    cBracket (mode n) (mode m) = fun x D =>
      I * ((m : ℂ) * (|n| : ℤ) - (n : ℂ) * (|m| : ℤ)) * wave (n + m) (|n| + |m|) x D :=
  cBracket_wave n |n| m |m|

/-- The two multipliers are constants only in the fast variables. -/
theorem cBracket_scaled (a b : ℂ) (n q m r : ℤ) :
    cBracket (fun x D => a * wave n q x D) (fun x D => b * wave m r x D) =
      fun x D => (a * b) * cBracket (wave n q) (wave m r) x D := by
  funext x D
  unfold cBracket
  rw [((wave_dx n q x D).const_mul a).deriv, ((wave_dD m r x D).const_mul b).deriv,
    ((wave_dD n q x D).const_mul a).deriv, ((wave_dx m r x D).const_mul b).deriv,
    (wave_dx n q x D).deriv, (wave_dD m r x D).deriv, (wave_dD n q x D).deriv,
    (wave_dx m r x D).deriv]
  ring

/-- The frequency deficit relative to the depth exponent stays equal to twice p. -/
theorem cBracket_step (p s b : ℕ) (a : ℂ) :
    cBracket (fun x D => a * wave ((s : ℤ) - p) ((p : ℤ) + s) x D) (mode b) =
      fun x D => (a * (2 * I * p * b)) * wave (((s + b : ℕ) : ℤ) - p)
        ((p : ℤ) + ((s + b : ℕ) : ℤ)) x D := by
  have h := cBracket_scaled a 1 ((s : ℤ) - p) ((p : ℤ) + s) b |(b : ℤ)|
  simp only [one_mul, mul_one, cBracket_wave, abs_of_nonneg (Int.natCast_nonneg b)] at h
  unfold mode
  rw [abs_of_nonneg (Int.natCast_nonneg b), h]
  funext x D
  rw [Int.natCast_add, show (s : ℤ) - p + b = s + b - (p : ℤ) by ring, add_assoc]
  push_cast
  ring

/-- Left-nested Poisson brackets, starting with the negative frequency. -/
def nest (p : ℕ) (bs : List ℕ) :=
  bs.foldl (fun H (b : ℕ) => cBracket H (mode b)) (mode (-(p : ℤ)))

def factor (p : ℕ) (bs : List ℕ) : ℂ :=
  (bs.map (fun b : ℕ => 2 * I * (p : ℂ) * b)).prod

theorem factor_ne_zero (p : ℕ) (bs : List ℕ) (hp : 0 < p) (hb : ∀ b ∈ bs, 0 < b) :
    factor p bs ≠ 0 := by
  induction bs with
  | nil => simp [factor]
  | cons b bs ih =>
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hb b (by simp)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      hp') hb') (ih fun c hc => hb c (List.mem_cons_of_mem _ hc))

theorem nest_from (p s : ℕ) (bs : List ℕ) (a : ℂ) :
    bs.foldl (fun H (b : ℕ) => cBracket H (mode b))
      (fun x D => a * wave ((s : ℤ) - p) ((p : ℤ) + s) x D) =
    fun x D => (a * factor p bs) * wave (((s + bs.sum : ℕ) : ℤ) - p)
      ((p : ℤ) + ((s + bs.sum : ℕ) : ℤ)) x D := by
  induction bs generalizing s a with
  | nil => simp [factor]
  | cons b bs ih =>
    rw [List.foldl_cons, cBracket_step, ih, List.sum_cons, Nat.add_assoc]
    simp only [factor, List.map_cons, List.prod_cons, mul_assoc]

theorem nest_formula (p : ℕ) (bs : List ℕ) :
    nest p bs = fun x D =>
      factor p bs * wave ((bs.sum : ℤ) - p) ((p : ℤ) + bs.sum) x D := by
  simpa [nest, mode, abs_of_nonneg (Int.natCast_nonneg p)] using nest_from p 0 bs 1

theorem nest_eq (p : ℕ) (bs : List ℕ) (_hb : ∀ b ∈ bs, 0 < b) :
    nest p bs = fun x D =>
      factor p bs * wave ((bs.sum : ℤ) - p) ((p : ℤ) + bs.sum) x D :=
  nest_formula p bs

theorem nest_diff (p : ℕ) (bs : List ℕ) (hb : ∀ b ∈ bs, 0 < b) (x D : ℝ) :
    DifferentiableAt ℝ (fun t => nest p bs t D) x ∧ DifferentiableAt ℝ (nest p bs x) D := by
  rw [nest_eq p bs hb]
  exact ⟨((wave_dx _ _ x D).const_mul _).differentiableAt,
    ((wave_dD _ _ x D).const_mul _).differentiableAt⟩

/-- Use r ones and one positive remainder. No sign restriction on n is needed. -/
theorem partition_positive (p : ℕ) (n : ℤ) (r : ℕ) (hs : (r : ℤ) + 1 ≤ p + n) :
    ∃ bs : List ℕ, bs.length = r + 1 ∧ (∀ b ∈ bs, 0 < b) ∧ (bs.sum : ℤ) = p + n := by
  let u := ((p : ℤ) + n - r).toNat
  have hu : 0 < u := by unfold u; omega
  have hsum (k : ℕ) : (List.replicate k 1 : List ℕ).sum = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.add_comm]
  refine ⟨u :: List.replicate r 1, by simp, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hu
    · have he := (List.mem_replicate.mp hb).2
      omega
  · rw [List.sum_cons, hsum]
    unfold u
    omega

theorem realize_mode (p : ℕ) (n : ℤ) (r : ℕ) (hp : 0 < p) (hs : (r : ℤ) + 1 ≤ p + n) :
    ∃ bs : List ℕ, bs.length = r + 1 ∧ (∀ b ∈ bs, 0 < b) ∧ factor p bs ≠ 0 ∧
      nest p bs = fun x D => factor p bs * wave n (2 * p + n) x D := by
  obtain ⟨bs,hl,hb,hq⟩ := partition_positive p n r hs
  refine ⟨bs,hl,hb,factor_ne_zero p bs hp hb,?_⟩
  rw [nest_formula, hq, show (p : ℤ) + n - p = n by omega,
    show (p : ℤ) + (p + n) = 2 * p + n by omega]

/-- A single threshold covers all requested lengths and every subsequent depth step. -/
theorem realize_tail (n : ℤ) (k : ℕ) :
    ∃ P : ℕ, ∀ p ≥ P, 0 < p ∧ ∀ r < k, ∃ bs : List ℕ,
      bs.length = r + 1 ∧ (∀ b ∈ bs, 0 < b) ∧ factor p bs ≠ 0 ∧
      nest p bs = fun x D => factor p bs * wave n (2 * p + n) x D := by
  refine ⟨n.natAbs + k + 1, fun p hp => ⟨by omega, fun r hr => ?_⟩⟩
  exact realize_mode p n r (by omega) (by omega)

end SingleControl.WavePacket
