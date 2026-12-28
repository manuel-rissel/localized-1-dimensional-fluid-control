module
public import Boundary.TubeProfile

/-!
# Data visible to a narrow neighbourhood of a reference curve

The left end of the interval is either time zero or a section outside
the domain. All wall contacts in the window must carry values close to
the same number. The definition involves no unknown parabolic solution.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory Set

def PathWindow {Ω : Set Plane} (D : ℝ → Scalar Ω →L[ℝ] H Ω) (κ T : ℝ)
    (u₀ : Scalar Ω) (f : ℝ → Plane → ℝ) (x : Plane) (k η decay : ℝ) : Prop :=
  ∃ (a L q : ℝ) (z v : ℝ → Vec) (e : ℝ → ℝ),
    let c := Real.exp (-((3+L)*(T-a))) / 2
    0 ≤ a ∧ a ≤ T ∧ 0 ≤ L ∧ 0 < q ∧
    AbsolutelyContinuousOnInterval z 0 (T-a) ∧
    MemLp v 2 (volume.restrict (Icc 0 (T-a))) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (T-a)), HasDerivAt z (v t) t) ∧
    MemLp e 2 (volume.restrict (Icc 0 (T-a))) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (T-a)), 0 ≤ e t) ∧
    (∫ t in (0:ℝ)..T-a, e t) ≤ c*q ∧ 2*κ ≤ (c*q)^2 ∧ decay ≤ (3/4)*(c*q)^2/κ ∧
    z (T-a) = vector x ∧
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (T-a)), ∃ U : H Ω,
      (∀ p : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω, D (a+t) p y = p y • U y) ∧
      ∀ᵐ y ∂volume.restrict Ω, ‖U y-v t‖ ≤ L*‖vector y-z t‖+e t) ∧
    ((a = 0 ∧ ∀ᵐ y ∂volume.restrict Ω, ‖vector y-z 0‖ < q → |u₀ y-k| ≤ η) ∨
      (∀ y ∈ Ω, q ≤ ‖vector y-z 0‖)) ∧
    ∀ t ∈ Icc 0 (T-a), ∀ y ∈ frontier Ω, ‖vector y-z t‖ < q → |f (a+t) y-k| ≤ η

end LocalizedBoundary
