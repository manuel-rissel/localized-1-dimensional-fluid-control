module
public import SingleControl.ChartEven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Odd primitives of even monomials -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary.Spatial SingleControl.Bracket
open scoped ContDiff

inductive OddPoly : (Plane → ℝ) → Prop
  | basic (a : ℝ) (i j : ℕ) : OddPoly (fun x => a * mon i (2*j+1) x)
  | add {p q} : OddPoly p → OddPoly q → OddPoly (p + q)

variable {p q : Plane → ℝ} {x y : ℝ}

theorem OddPoly.smooth (hp : OddPoly p) : ContDiff ℝ 2 p := by
  induction hp with
  | basic => unfold mon; fun_prop
  | add _ _ h k => exact h.add k

theorem OddPoly.zero (hp : OddPoly p) (x : ℝ) : p (x,0) = 0 := by
  induction hp with
  | basic => simp [mon]
  | add _ _ h k => simp [h,k]

def X (f : Plane → ℝ) (z : Plane) := fderiv ℝ f z one
def Y (f : Plane → ℝ) (z : Plane) := fderiv ℝ f z two

theorem horizontal (hp : DifferentiableAt ℝ p (x,y)) :
    HasDerivAt (fun t => p (t,y)) (X p (x,y)) x :=
  hp.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

theorem vertical (hp : DifferentiableAt ℝ p (x,y)) :
    HasDerivAt (fun t => p (x,t)) (Y p (x,y)) y :=
  hp.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

theorem Y_add (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    Y (p+q) = Y p + Y q := by
  ext z
  simp only [Y, fderiv_add (hp z) (hq z), Pi.add_apply,add_apply]

theorem X_add (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    X (p+q) = X p + X q := by
  ext z
  simp only [X, fderiv_add (hp z) (hq z), Pi.add_apply,add_apply]

theorem Y_smooth (hp : ContDiff ℝ 2 p) : ContDiff ℝ 1 (Y p) :=
  (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem mixed_add (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) :
    X (Y (p+q)) = X (Y p) + X (Y q) := by
  rw [Y_add (hp.differentiable (by norm_num)) (hq.differentiable (by norm_num)),
    X_add ((Y_smooth hp).differentiable (by simp)) ((Y_smooth hq).differentiable (by simp))]

theorem Y_monomial (a : ℝ) (i j : ℕ) :
    Y (fun z => a * mon i (2*j+1) z) =
      fun z => a * ((2*j:ℕ)+1:ℝ) * mon i (2*j) z := by
  funext z
  obtain ⟨x,y⟩ := z
  have h := vertical (x := x) (y := y)
    ((OddPoly.basic a i j).smooth.differentiable (by norm_num) (x,y))
  apply h.unique
  convert ((((hasDerivAt_id' y).pow (2*j+1)).const_mul (x^i)).const_mul a) using 1 <;> simp [mon]
  ring

theorem primitive (hp : EvenPoly p) : ∃ P, OddPoly P ∧ X (Y P) = p ∧ ∀ y, Y P (0,y) = 0 := by
  induction hp with
  | basic a i j =>
    let b : ℝ := a / (((i:ℝ)+1) * (((2*j:ℕ):ℝ)+1))
    refine ⟨_,.basic b (i+1) j, ?_, ?_⟩
    · rw [Y_monomial]
      funext z
      obtain ⟨x,y⟩ := z
      have h := horizontal (p := fun z => b * ((2*j:ℕ)+1:ℝ) * mon (i+1) (2*j) z)
        (x := x) (y := y) (by unfold mon; fun_prop)
      apply h.unique
      convert ((((hasDerivAt_id' x).pow (i+1)).mul_const (y^(2*j))).const_mul
        (b * ((2*j:ℕ)+1:ℝ))) using 1 <;> simp [mon,b]
      field_simp
    · rw [Y_monomial]; simp [mon]
  | add _ _ h k =>
    obtain ⟨P,hP,eP,vP⟩ := h
    obtain ⟨Q,hQ,eQ,vQ⟩ := k
    refine ⟨_,hP.add hQ, by rw [mixed_add hP.smooth hQ.smooth,eP,eQ],?_⟩
    intro y
    rw [Y_add (hP.smooth.differentiable (by norm_num)) (hQ.smooth.differentiable (by norm_num))]
    simp [vP,vQ]

end SingleControl.Chart
