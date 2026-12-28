module
public import Boundary.SwitchedGeometry
public import Boundary.LeadingPulse

/-!
# A cycle parametrized by the pulse clock

The function γ is written in normalized time from 0 to 3.
The three autonomous orbits have the same parametrization as the
switched scalar after changing to displacement time.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Switched
open Set Spatial Characteristics
variable {X Y : Plane → Plane} {A : ℝ}

def travel (r : ℝ) := displacement Profiles.ρ r

structure CycleTrack (p : Pair X Y A) (d : ℝ) (γ : ℝ → Plane) : Prop where
  first : ∀ r ∈ Icc (0:ℝ) 1, γ r = p.α.move (d * travel r) (γ 0)
  second : ∀ r ∈ Icc (0:ℝ) 1, γ (1+r) = p.β.move (-(d/5) * travel r) (γ 1)
  third : ∀ r ∈ Icc (0:ℝ) 1, γ (2+r) = p.α.move (-(d/5) * travel r) (γ 2)

def AllCycles (p : Pair X Y A) (S : ℝ) (n : ℕ) (γ : ℝ → Plane) : Prop :=
  ∀ j < n, CycleTrack p (S/n) (fun r => γ (cycleTime S S 1 n j r))

end LocalizedBoundary.Switched
