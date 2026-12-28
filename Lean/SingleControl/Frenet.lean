module
public import SingleControl.Curvature

/-! # Equal curvatures on positively oriented arcs

The scalar product and determinant of the two normals are constant.
Their values give the rotation. The translation is then fixed by any
one point. The Euclidean metric uses the physical coordinate squares.
-/
@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Set Filter LocalizedBoundary.Spatial

structure Rigid where
  a : ℝ
  b : ℝ
  p : Plane
  unit : a ^ 2 + b ^ 2 = 1

def Rigid.linear (R : Rigid) (z : Plane) : Plane :=
  (R.a*z.1 - R.b*z.2,R.b*z.1 + R.a*z.2)

def Rigid.act (R : Rigid) (z : Plane) : Plane := R.linear z + R.p

theorem Rigid.smooth (R : Rigid) : ContDiff ℝ (⊤ : ℕ∞) R.act := by
  unfold act linear
  fun_prop

theorem Rigid.euclidean (R : Rigid) (z w : Plane) :
    ((R.act z).1 - (R.act w).1)^2 + ((R.act z).2 - (R.act w).2)^2 =
      (z.1 - w.1)^2 + (z.2 - w.2)^2 := by
  simp only [act,linear,Prod.fst_add,Prod.snd_add]
  linear_combination ((z.1-w.1)^2 + (z.2-w.2)^2) * R.unit

structure Arc where
  point : ℝ → Plane
  nx : ℝ → ℝ
  ny : ℝ → ℝ

def Arc.normal (A : Arc) (s : ℝ) : Plane := (A.nx s,A.ny s)

structure Frenet (A : Arc) (κ : ℝ → ℝ) (J : Set ℝ) : Prop where
  unit : ∀ s ∈ J, A.nx s ^ 2 + A.ny s ^ 2 = 1
  dx : ∀ s ∈ J, HasDerivAt (fun t => (A.point t).1) (-A.ny s) s
  dy : ∀ s ∈ J, HasDerivAt (fun t => (A.point t).2) (A.nx s) s
  dnx : ∀ s ∈ J, HasDerivAt A.nx (-κ s * A.ny s) s
  dny : ∀ s ∈ J, HasDerivAt A.ny (κ s * A.nx s) s

variable {A B : Arc} {κ : ℝ → ℝ} {J : Set ℝ}

private theorem flat {f : ℝ → ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (hd : ∀ s ∈ J, HasDerivAt f 0 s) : ∃ a, ∀ s ∈ J, f s = a :=
  ho.exists_is_const_of_deriv_eq_zero hc (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)

private theorem angles (ho : IsOpen J) (hc : IsPreconnected J) (hne : J.Nonempty)
    (h : Frenet A κ J) (g : Frenet B κ J) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ∀ s ∈ J,
      B.nx s = a * A.nx s - b * A.ny s ∧ B.ny s = b * A.nx s + a * A.ny s := by
  obtain ⟨a,ha⟩ := flat (f := fun t => A.nx t * B.nx t + A.ny t * B.ny t) ho hc (by
    intro s hs
    convert ((h.dnx s hs).mul (g.dnx s hs)).add ((h.dny s hs).mul (g.dny s hs)) using 1
    ring)
  obtain ⟨b,hb⟩ := flat (f := fun t => A.nx t * B.ny t - A.ny t * B.nx t) ho hc (by
    intro s hs
    convert ((h.dnx s hs).mul (g.dny s hs)).sub ((h.dny s hs).mul (g.dnx s hs)) using 1
    ring)
  refine ⟨a,b,?_,?_⟩
  · obtain ⟨s,hs⟩ := hne
    rw [← ha s hs,← hb s hs]
    linear_combination (B.nx s ^ 2 + B.ny s ^ 2) * h.unit s hs + g.unit s hs
  intro s hs
  rw [← ha s hs,← hb s hs]
  constructor
  · linear_combination -B.nx s * h.unit s hs
  · linear_combination -B.ny s * h.unit s hs

theorem frenet_rigidity (ho : IsOpen J) (hc : IsPreconnected J) (hne : J.Nonempty)
    (h : Frenet A κ J) (g : Frenet B κ J) :
    ∃ R : Rigid, ∀ s ∈ J, R.act (A.point s) = B.point s ∧
      R.linear (A.normal s) = B.normal s := by
  obtain ⟨a,b,hab,hm⟩ := angles ho hc hne h g
  obtain ⟨x,hx⟩ := flat (f := fun s => (B.point s).1 -
      (a * (A.point s).1 - b * (A.point s).2)) ho hc (by
    intro s hs
    convert (g.dx s hs).sub (((h.dx s hs).const_mul a).sub ((h.dy s hs).const_mul b)) using 1
    rw [(hm s hs).2]
    ring)
  obtain ⟨y,hy⟩ := flat (f := fun s => (B.point s).2 -
      (b * (A.point s).1 + a * (A.point s).2)) ho hc (by
    intro s hs
    convert (g.dy s hs).sub (((h.dx s hs).const_mul b).add ((h.dy s hs).const_mul a)) using 1
    rw [(hm s hs).1]
    ring)
  refine ⟨⟨a,b,(x,y),hab⟩,fun s hs => ⟨Prod.ext ?_ ?_,?_⟩⟩
  · exact (sub_eq_iff_eq_add'.mp (hx s hs)).symm
  · exact (sub_eq_iff_eq_add'.mp (hy s hs)).symm
  · exact Prod.ext (hm s hs).1.symm (hm s hs).2.symm

end SingleControl.Rigidity
