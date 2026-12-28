module
public import Boundary.Statement

/-! # Square lattice for spatial averaging -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open Set

abbrev Index := ℤ × ℤ

def Adj (i j : Index) : Prop :=
  (i.1 = j.1 ∧ |i.2-j.2| = 1) ∨ (i.2 = j.2 ∧ |i.1-j.1| = 1)

def cell (h : ℝ) (i : Index) : Set (ℝ × ℝ) :=
  Ico (h*i.1) (h*(i.1+1)) ×ˢ Ico (h*i.2) (h*(i.2+1))

def closedCell (h : ℝ) (i : Index) : Set (ℝ × ℝ) :=
  Icc (h*i.1) (h*(i.1+1)) ×ˢ Icc (h*i.2) (h*(i.2+1))

end SingleControl.Lattice
