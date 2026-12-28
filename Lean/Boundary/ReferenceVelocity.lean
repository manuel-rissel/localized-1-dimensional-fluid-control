module

public import Boundary.LeadingPulse
public import Boundary.Lifts

/-!
# The prescribed velocity on the fast time scale

Use the same extensions of the two harmonic fields as in the switched
flows. Their coefficients are the leading pulse and the negative of
the reversal pulse.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

def referenceVelocity (w : HarmonicLifts c) (S : ℝ) (n : ℕ) (t : ℝ) (y : Plane) : Vec :=
  leading S n t • vector ((w.first.extend w.mean.dom.bounded.closure).Z y) -
    outgoing S n t • vector (((w.first.second w.mean.meanStream).extend
      w.mean.dom.bounded.closure).Z y)

theorem referenceVelocity_eq (w : HarmonicLifts c) (S : ℝ) (n : ℕ) (t : ℝ)
    {y : Plane} (hy : y ∈ closure Ω) :
    referenceVelocity w S n t y = leading S n t • vector (Extension.field w.first.ψ y) -
      outgoing S n t • vector (Extension.field (w.first.second w.mean.meanStream).ψ y) := by
  rw [referenceVelocity,(w.first.extend w.mean.dom.bounded.closure).agree y hy,
    ((w.first.second w.mean.meanStream).extend w.mean.dom.bounded.closure).agree y hy]

end LocalizedBoundary
