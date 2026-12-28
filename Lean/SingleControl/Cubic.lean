module
public import SingleControl.Legs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Cubic remainder of a four-leg commutator -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

theorem smooth_time {u : Plane → ℝ → Plane}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × Plane => u p.2 p.1)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => iteratedDeriv n (u p.2) p.1) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    let f := fun p : ℝ × Plane => iteratedDeriv n (u p.2) p.1
    have he : (fun p : ℝ × Plane => iteratedDeriv (n+1) (u p.2) p.1) =
        fun p => fderiv ℝ f p (1,0) := by
      funext p
      obtain ⟨t,x⟩ := p
      rw [iteratedDeriv_succ]
      have h := (ih.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      exact h.deriv
    rw [he]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem value_two {u : ℝ → Plane} {x b : Plane}
    (hu : Jet u x 0 ((2:ℝ) • b)) (s : ℝ) :
    taylorWithinEval u 2 (Icc 0 1) 0 s = x + s^2 • b := by
  have he (n : ℕ) : iteratedDerivWithin n u (Icc 0 1) 0 = iteratedDeriv n u 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hu.smooth.of_le (by simp)).contDiffAt (left_mem_Icc.mpr zero_le_one)
  rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,taylor_within_zero_eval,
    he,he,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,hu.first.deriv,
    iteratedDeriv_one,hu.second.deriv,hu.value]
  norm_num [smul_smul,Nat.factorial]
  module

theorem cubic {u : Plane → ℝ → Plane} {b : Plane → Plane}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × Plane => u p.2 p.1))
    (hv : ∀ x, Jet (u x) x 0 ((2:ℝ) • b x)) {C : Set Plane} (hc : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ s ∈ Icc (0:ℝ) 1,
      ‖u x s - (x + s^2 • b x)‖ ≤ M * s^3 := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    (smooth_time hu 3).continuous.continuousOn
  refine ⟨|M|,abs_nonneg _,fun x hx s hs => ?_⟩
  have hd : ContDiff ℝ (↑(2:ℕ)+1) (u x) := (hv x).smooth.of_le (by simp)
  have h : ∀ y ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (2+1) (u x) (Icc 0 1) y‖ ≤ |M| := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hv x).smooth.of_le (by simp)).contDiffAt hy]
    exact (hM (y,x) ⟨hy,hx⟩).trans (le_abs_self M)
  have hh := taylor_mean_remainder_bound zero_le_one hd.contDiffOn hs h
  rw [value_two (hv x),sub_zero] at hh
  norm_num [Nat.factorial] at hh
  exact hh.trans (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1 _)) (by norm_num))

variable {K D : Set Plane} {ψ φ : Plane → ℝ}
    (g : Extension.Flow K ψ) (h : Extension.Flow D φ)

theorem joint_leg (s : ℝ) {u : Plane → ℝ → Plane}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × Plane => u p.2 p.1)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => leg g s (u p.2) p.1) :=
  g.joint.comp ((contDiff_const.mul contDiff_fst).prodMk hu)

theorem joint_word : ContDiff ℝ ∞ (fun p : ℝ × Plane => word g h p.2 p.1) :=
  by
    have H₁ := joint_leg g 1 (u := fun x _ => x) contDiff_snd
    have H₂ := joint_leg h 1 (u := fun x => leg g 1 (fun _ => x)) H₁
    have H₃ := joint_leg g (-1) (u := fun x => leg h 1 (leg g 1 (fun _ => x))) H₂
    exact joint_leg h (-1)
      (u := fun x => leg g (-1) (leg h 1 (leg g 1 (fun _ => x)))) H₃

theorem four_legs {C : Set Plane} (hc : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ s ∈ Icc (0:ℝ) 1,
      ‖word g h x s - (x + s^2 • commutator g.Z h.Z x)‖ ≤ M * s^3 :=
  cubic (joint_word g h) (orientation g h) hc

end SingleControl.Bracket
