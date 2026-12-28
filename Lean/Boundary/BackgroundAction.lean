module
public import Boundary.BackgroundPair
public import Boundary.TangentJet

/-!
# The force produced by the lift

The first two terms are linear in the unknown jet. The third accounts
for the background stress exactly once. Viscosity and the time derivative
of the lift give the last two terms.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set
open scoped ContDiff

variable {Ω : Set Plane} {A B : Background Ω}

structure Action (q : Background Ω) where
  M : Jet Ω →L[ℝ] H Ω
  N : Jet Ω →L[ℝ] H Ω
  L : H Ω
  pair : ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ j : H1 Ω, forcePair (M j.val) φ = stressPair (q.j.val 0) (j.val 0) φ) ∧
    (∀ j : H1 Ω, forcePair (N j.val) φ = stressPair (j.val 0) (q.j.val 0) φ) ∧
    forcePair L φ = viscousPair q.j.val φ

namespace Action
variable (m : Action A) (n : Action B)

def mixed (a b : ℝ) : Jet Ω →L[ℝ] H Ω :=
  a • (m.M + m.N) + b • (n.M + n.N)

def offset (ν a b da db : ℝ) : H Ω :=
  (a • m.M + b • n.M) (a • A.j.val + b • B.j.val) -
    ν • (a • m.L + b • n.L) - (da • A.j.val 0 + db • B.j.val 0)

def load (ν a b da db : ℝ) (v : H1 Ω) : H Ω :=
  m.offset n ν a b da db + m.mixed n a b v.val

end Action
end LocalizedBoundary
