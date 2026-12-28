module
public import SingleControl.WavePacketWord
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second differentials of the four quadratic comparison maps -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Set
open scoped ContDiff

/-- The comparison paths here are polynomials in the time at each new leg.
No differentiability of the chosen approximating scripts in time is needed. -/
structure Jet (u : ℝ → E) (x v a : E) : Prop where
  smooth : ContDiff ℝ ∞ u
  value : u 0 = x
  first : HasDerivAt u v 0
  second : HasDerivAt (deriv u) a 0

variable {X Y : VF} {u w : ℝ → E} {x y v z a b : E}

theorem Jet.start (x : E) : Jet (fun _ => x) x 0 0 :=
  ⟨contDiff_const,rfl,hasDerivAt_const _ _,by simp; exact hasDerivAt_const _ _⟩

theorem Jet.add (h : Jet u x v a) (k : Jet w y z b) :
    Jet (fun t => u t + w t) (x+y) (v+z) (a+b) := by
  have he : deriv (fun t => u t + w t) = deriv u + deriv w := by
    funext t
    exact (((h.smooth.differentiable (by simp) t).hasDerivAt).fun_add
      (k.smooth.differentiable (by simp) t).hasDerivAt).deriv
  exact ⟨h.smooth.add k.smooth, by rw [h.value,k.value], h.first.fun_add k.first,
    by rw [he]; exact h.second.add k.second⟩

theorem Jet.linear (h : ContDiff ℝ ∞ u) :
    Jet (fun t : ℝ => t • u t) 0 (u 0) ((2:ℝ) • deriv u 0) := by
  obtain ⟨hd,hs⟩ := contDiff_infty_iff_deriv.mp h
  have he : deriv (fun t : ℝ => t • u t) = fun t => t • deriv u t + u t := by
    funext t
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul (hd t).hasDerivAt).deriv
  refine ⟨contDiff_id.smul h,by simp,?_,?_⟩
  · simpa only [zero_smul,one_smul,zero_add] using!
      (hasDerivAt_id' (0:ℝ)).smul (hd 0).hasDerivAt
  rw [he]
  have h' := (hs.differentiable (by simp) 0).hasDerivAt
  simpa only [zero_smul,one_smul,zero_add,two_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul h').add (hd 0).hasDerivAt)

theorem Jet.quadratic (h : ContDiff ℝ ∞ u) :
    Jet (fun t : ℝ => (t^2 / 2) • u t) 0 0 (u 0) := by
  have h₁ := Jet.linear (u := fun t => (1/2 : ℝ) • u t) ((contDiff_const (c := (1/2:ℝ))).smul h)
  have h₂ := Jet.linear h₁.smooth
  rw [h₁.value,h₁.first.deriv,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at h₂
  convert h₂ using 1
  funext t
  rw [smul_smul,smul_smul]
  congr 1
  ring

theorem Jet.leg (h : Jet u x v a) (hX : ContDiff ℝ ∞ X) :
    Jet (fun t => quad X t (u t)) x (v+X x)
      (a + (2:ℝ) • fderiv ℝ X x v + fderiv ℝ X x (X x)) := by
  have hu : ContDiff ℝ ∞ (fun t => X (u t)) := hX.comp h.smooth
  have hd : deriv (fun t => X (u t)) 0 = fderiv ℝ X (u 0) v :=
    ((hX.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h.first).deriv
  have hw : ContDiff ℝ ∞ (fun t => fderiv ℝ X (u t) (X (u t))) :=
    ((hX.fderiv_right (m := ∞) (by simp)).comp h.smooth).clm_apply hu
  simpa only [quad,hd,h.value,add_zero] using (h.add (Jet.linear hu)).add (Jet.quadratic hw)

/-- Four comparisons in the order X, Y, -X, -Y. -/
def four (X Y : VF) (s : ℝ) (x : E) :=
  quad (-Y) s (quad (-X) s (quad Y s (quad X s x)))

theorem jet_four (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) (x : E) :
    Jet (fun s => four X Y s x) x 0 ((2:ℝ) • VectorField.lieBracket ℝ X Y x) := by
  have h := ((((Jet.start x).leg hx).leg hy).leg (X := -X) hx.neg).leg (X := -Y) hy.neg
  simp only [fderiv_neg,Pi.neg_apply,neg_apply,map_zero,map_add,map_neg] at h
  unfold four VectorField.lieBracket
  convert h using 1 <;> module

theorem quad_smooth (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p : ℝ × E => quad X p.1 p.2) := by
  have hx' := hx.comp (contDiff_snd (E := ℝ))
  exact (contDiff_snd.add (contDiff_fst.smul hx')).add
    (((contDiff_fst.pow 2).div_const 2).smul
      (((hx.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply hx'))

theorem four_smooth (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p : ℝ × E => four X Y p.1 p.2) := by
  have h₁ := (quad_smooth hy).comp (contDiff_fst.prodMk (quad_smooth hx))
  have h₂ := (quad_smooth (X := -X) hx.neg).comp (contDiff_fst.prodMk h₁)
  exact (quad_smooth (X := -Y) hy.neg).comp (contDiff_fst.prodMk h₂)

theorem jet_time {F : ℝ → VF}
    (hf : ContDiff ℝ ∞ (fun p : ℝ × E => F p.1 p.2)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => iteratedDeriv n (fun t => F t p.2) p.1) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let f := fun p : ℝ × E => iteratedDeriv n (fun t => F t p.2) p.1
    have he : (fun p : ℝ × E => iteratedDeriv (n+1) (fun t => F t p.2) p.1) =
        fun p => fderiv ℝ f p (1,0) := by
      funext p
      obtain ⟨t,x⟩ := p
      rw [iteratedDeriv_succ]
      have h := (ih.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      exact h.deriv
    rw [he]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
theorem Jet.taylor (hu : Jet u x 0 ((2:ℝ) • b)) (s : ℝ) :
    taylorWithinEval u 2 (Icc 0 1) 0 s = x + s^2 • b := by
  have he (n : ℕ) : iteratedDerivWithin n u (Icc 0 1) 0 = iteratedDeriv n u 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hu.smooth.of_le (by simp)).contDiffAt (left_mem_Icc.mpr zero_le_one)
  rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,taylor_within_zero_eval,
    he,he,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,hu.first.deriv,
    iteratedDeriv_one,hu.second.deriv,hu.value]
  norm_num [smul_smul,Nat.factorial]
  module

theorem four_cubic (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) {C : Set E}
    (hc : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ s ∈ Icc (0:ℝ) 1,
      ‖four X Y s x - (x + s^2 • VectorField.lieBracket ℝ X Y x)‖ ≤ M * s^3 := by
  have hv := jet_four hx hy
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    (jet_time (F := four X Y) (four_smooth hx hy) 3).continuous.continuousOn
  refine ⟨|M|,abs_nonneg _,fun x hx' s hs => ?_⟩
  have hd : ContDiff ℝ (↑(2:ℕ)+1) (fun t => four X Y t x) := (hv x).smooth.of_le (by simp)
  have h : ∀ y ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (2+1) (fun t => four X Y t x)
      (Icc 0 1) y‖ ≤ |M| := by
    intro y hy'
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hv x).smooth.of_le (by simp)).contDiffAt hy']
    exact (hM (y,x) ⟨hy',hx'⟩).trans (le_abs_self M)
  have hh := taylor_mean_remainder_bound zero_le_one hd.contDiffOn hs h
  rw [(hv x).taylor,sub_zero] at hh
  norm_num [Nat.factorial] at hh
  exact hh.trans (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1 _)) (by norm_num))

end SingleControl.WavePacket.Word
