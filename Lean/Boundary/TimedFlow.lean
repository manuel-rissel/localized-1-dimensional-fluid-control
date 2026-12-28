module
public import Boundary.ReferenceArc

/-!
# A smooth evolution on the reference time interval

The time arguments of move are the starting time and the observation time.
Escape describes the motion of the wall points that carry the reversal pulse.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial Metric
open scoped ContDiff

structure TimedFlow (V : ℝ → Plane → Vec) where
  move : ℝ → ℝ → Plane → Plane
  identity : ∀ s y, move s s y = y
  group : ∀ s t r y, move t r (move s t y) = move s r y
  smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => move p.1.1 p.1.2 p.2)
  curve : ∀ s y t, HasDerivAt (fun r => vector (move s r y)) (V t (move s t y)) t

def Escape (Ω : Set Plane) {V : ℝ → Plane → Vec} (g : TimedFlow V) (S : ℝ)
    (f : ℝ → Plane → ℝ) : Prop :=
  ∃ h m : ℝ, 0 < h ∧ 0 < m ∧
    ∀ s ∈ Icc 0 S, ∀ y ∈ frontier Ω, f s y ≠ 0 →
      s+h ≤ S ∧ (∀ t ∈ Icc s (s+h), g.move s t y ∉ Ω) ∧
        m ≤ infDist (g.move s (s+h) y) (closure Ω)

end LocalizedBoundary
