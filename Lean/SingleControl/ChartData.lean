module
public import SingleControl.ChartPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Simultaneous matching of the mixed derivative and one trace -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary.Spatial SingleControl.Bracket
open scoped ContDiff

variable {p q : Plane → ℝ} {x y : ℝ}

theorem seed (hq : EvenPoly q) :
    ∃ Q, OddPoly Q ∧ X (Y Q) = 0 ∧ ∀ y, Y Q (0,y) = q (0,y) := by
  induction hq with
  | basic a i j =>
    let b := a * (0:ℝ)^i / (((2*j:ℕ):ℝ)+1)
    refine ⟨_,.basic b 0 j, ?_, ?_⟩
    · rw [Y_monomial]
      funext z
      obtain ⟨x,y⟩ := z
      have h := horizontal (p := fun z => b * ((2*j:ℕ)+1:ℝ) * mon 0 (2*j) z)
        (x := x) (y := y) (by unfold mon; fun_prop)
      exact h.unique (by simpa only [mon,pow_zero,one_mul,Pi.zero_apply] using! hasDerivAt_const x (b * ((2*j:ℕ)+1:ℝ) * y^(2*j)))
    · rw [Y_monomial]
      intro y
      simp only [mon,b,pow_zero,one_mul]
      field_simp
  | add _ _ h k =>
    obtain ⟨P,hP,eP,vP⟩ := h
    obtain ⟨Q,hQ,eQ,vQ⟩ := k
    refine ⟨_,hP.add hQ, by rw [mixed_add hP.smooth hQ.smooth,eP,eQ,zero_add],?_⟩
    intro y
    rw [Y_add (hP.smooth.differentiable (by norm_num)) (hQ.smooth.differentiable (by norm_num))]
    simp [vP,vQ]

theorem solve_data (hp : EvenPoly p) (hq : EvenPoly q) :
    ∃ P, OddPoly P ∧ X (Y P) = p ∧ ∀ y, Y P (0,y) = q (0,y) := by
  obtain ⟨P,hP,eP,vP⟩ := primitive hp
  obtain ⟨Q,hQ,eQ,vQ⟩ := seed hq
  refine ⟨_,hP.add hQ, by rw [mixed_add hP.smooth hQ.smooth,eP,eQ,add_zero],?_⟩
  intro y
  rw [Y_add (hP.smooth.differentiable (by norm_num)) (hQ.smooth.differentiable (by norm_num))]
  simp [vP,vQ]

theorem X_smooth (hp : ContDiff ℝ 2 p) : ContDiff ℝ 1 (X p) :=
  (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem commute (hp : ContDiff ℝ 2 p) (z : Plane) : Y (X p) z = X (Y p) z := by
  have h := hp.contDiffAt (x := z)
  unfold Y X
  rw [columns h,columns h]
  exact (h.isSymmSndFDerivAt (by simp)) two one

theorem vanish (hp : ContDiff ℝ 2 p) (hz : ∀ t, p (t,0) = 0) (x : ℝ) : X p (x,0) = 0 :=
  (horizontal (hp.differentiable (by norm_num) (x,0))).unique
    (by simpa only [hz] using! hasDerivAt_const x (0:ℝ))

end SingleControl.Chart
