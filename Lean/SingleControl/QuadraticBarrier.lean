module

public import Boundary.LayerDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quadratic bound for a thin source
We retain the bounded exponential in the torsion barrier of
`Boundary.TorsionBarrier`, instead of using its linear bound. -/

@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {u : Plane → ℝ}

private def ramp (A q ε : ℝ) (u : Plane → ℝ) (x : Plane) : ℝ :=
  A * q^2 * (1 - Real.exp (-u x * q⁻¹)) + ε * u x

private theorem ramp_first (hu : ContDiff ℝ ∞ u) (q A ε : ℝ) :
    fderiv ℝ (ramp A q ε u) =
      (fun x => A * q * Real.exp (-u x * q⁻¹) + ε) • fderiv ℝ u := by
  funext x
  have h := (hu.differentiable (by simp) x).hasFDerivAt
  have he := (h.neg.mul_const q⁻¹).exp
  refine (((he.const_sub 1).const_mul (A * q^2)).add (h.const_mul ε)).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,neg_apply,Pi.smul_apply',Pi.neg_apply,smul_eq_mul]
  field_simp

private theorem ramp_second (hu : ContDiff ℝ ∞ u) {q : ℝ} (hq : 0 < q)
    (A ε : ℝ) (x v : Plane) :
    fderiv ℝ (fderiv ℝ (ramp A q ε u)) x v v =
      (A * q * Real.exp (-u x * q⁻¹) + ε) * fderiv ℝ (fderiv ℝ u) x v v -
        A * Real.exp (-u x * q⁻¹) * (fderiv ℝ u x v)^2 := by
  have h := (hu.differentiable (by simp) x).hasFDerivAt
  have he := (h.neg.mul_const q⁻¹).exp
  have hd := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hx := (((he.const_mul (A*q)).add_const ε).smul hd).fderiv
  simp only [Pi.neg_apply] at hx
  rw [ramp_first hu q,hx]
  simp only [add_apply,smul_apply,neg_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  field_simp
  ring

private theorem ramp_lap (hu : ContDiff ℝ ∞ u) {q : ℝ} (hq : 0 < q)
    (A ε : ℝ) {x : Plane} (hl : planarLap u x = -1) :
    planarLap (ramp A q ε u) x =
      -(A * Real.exp (-u x * q⁻¹) * (‖gradient u x‖^2 + q)) - ε := by
  rw [planarLap,ramp_second hu hq,ramp_second hu hq,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,gradient_zero,gradient_one]
  unfold planarLap at hl
  rw [sub_add_sub_comm,← mul_add,hl]
  ring

theorem quadratic_barrier {Ω : Set Plane} {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ∀ x ∈ frontier Ω, u x = 0) (hl : ∀ x ∈ Ω, planarLap u x = -1)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (ht : ∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ L * wallDist Ω x ∧
      c ≤ ‖gradient u x‖^2 + wallDist Ω x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 < q → 0 ≤ B → 0 ≤ ε →
      ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ frontier Ω, g x = 0) ∧
        ∀ x ∈ Ω, g x ≤ C * (B*q^2) + ε * u x ∧ planarLap g x ≤ -ε ∧
          (wallDist Ω x ≤ q → planarLap g x ≤ -B) := by
  let A := (Real.exp (-L) * c)⁻¹
  have hm := mul_pos (Real.exp_pos (-L)) hc
  have hA : 0 ≤ A := (inv_pos.mpr hm).le
  refine ⟨A,hA, ?_⟩
  intro q B ε hq hB hε
  have hAB := mul_nonneg hA hB
  refine ⟨ramp (A*B) q ε u,?_,?_,?_⟩
  · unfold ramp
    exact (contDiff_const.mul (contDiff_const.sub (hu.neg.mul contDiff_const).exp)).add
      (contDiff_const.mul hu)
  · intro x hx
    simp [ramp,hw x hx]
  intro x hx
  obtain ⟨_,huL,hgrad⟩ := ht x hx
  refine ⟨?_,?_⟩
  · unfold ramp
    rw [← mul_assoc A B]
    exact add_le_add (mul_le_of_le_one_right (mul_nonneg hAB (sq_nonneg _))
      (sub_le_self _ (Real.exp_pos _).le)) le_rfl
  rw [ramp_lap hu hq _ _ (hl x hx)]
  have hg := add_nonneg (sq_nonneg ‖gradient u x‖) hq.le
  constructor
  · exact sub_le_iff_le_add.mpr (by
      rw [neg_add_cancel]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hAB (Real.exp_pos _).le) hg))
  intro hdist
  have he : Real.exp (-L) ≤ Real.exp (-u x * q⁻¹) := by
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff,← div_eq_mul_inv,div_le_iff₀ hq]
    exact huL.trans (mul_le_mul_of_nonneg_left hdist hL)
  have hb : B ≤ A*B * Real.exp (-u x * q⁻¹) * (‖gradient u x‖^2 + q) := by
    rw [mul_assoc (A*B)]
    have hlow := hgrad.trans (add_le_add le_rfl hdist)
    calc
      B = A*B * (Real.exp (-L) * c) := by
        rw [mul_comm A, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul he hlow hc.le (Real.exp_pos _).le) hAB
  exact (sub_le_self _ hε).trans (neg_le_neg hb)

end SingleControl.Reversal
