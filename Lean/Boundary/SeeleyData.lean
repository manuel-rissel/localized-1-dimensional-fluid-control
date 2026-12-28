module
public import Boundary.Spatial

/-!
# Data for extension in a half-plane

We work with a family of bounded continuous representatives closed under
the two classical partial derivatives on the open negative half-plane.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Seeley
open Spatial

def row (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem row_apply (a b : ℝ) (x : Plane) : row a b x = a * x.1 + b * x.2 := rfl

structure Regular (S : Set (Plane → ℝ)) : Prop where
  cont : ∀ f ∈ S, Continuous f
  bound : ∀ f ∈ S, ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
  diff : ∀ f ∈ S, ∃ g ∈ S, ∃ h ∈ S,
    ∀ x : Plane, x.1 < 0 → HasFDerivAt f (row (g x) (h x)) x

def scale (n : ℕ) : ℝ := 1 - (2:ℝ)^(n+1)

def Weights (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, HasSum (fun n => a n * (scale n)^k) 1

def extend (a : ℕ → ℝ) (k : ℕ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  if x.1 ≤ 0 then f x
  else ∑' n, a n * (scale n)^k * f (scale n * x.1,x.2)

end LocalizedBoundary.Seeley
