module
public import Boundary.ReferenceArc
public import Boundary.Density

/-!
# The labels read by a returning trajectory

A trajectory either carries an old value without hitting the wall,
or can be continued beyond its first contact in backward time to
an exterior point. In the latter case only that contact is retained.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

def ExactRead {Ω : Set Plane} (S : ℝ) (V : ℝ → Plane → Vec) (q : TestSpace Ω)
    (f : ℕ → ℝ → Plane → ℝ) (k : ℕ → Scalar Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, ∃ (a L : ℝ) (z : ℝ → Vec), ReferenceArc Ω V S x a L z ∧
    ((a = 0 ∧ (∃ y ∈ Ω, vector y = z 0 ∧ ∀ n, k n x = representative Ω q y) ∧
      (∀ t ∈ Icc 0 (S-a), ∀ y ∈ frontier Ω, vector y ≠ z t)) ∨
    ((∀ y ∈ closure Ω, vector y ≠ z 0) ∧
      ∃ t₀ ∈ Icc 0 (S-a), ∃ y₀ ∈ frontier Ω, vector y₀ = z t₀ ∧
        (∀ t ∈ Icc 0 (S-a), ∀ y ∈ frontier Ω, vector y = z t → t = t₀ ∧ y = y₀) ∧
        ∀ n, k n x = f n (a+t₀) y₀))

end LocalizedBoundary
