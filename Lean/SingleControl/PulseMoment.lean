module

public import SingleControl.PulseExistence
public import SingleControl.PulseGradient
public import SingleControl.PulseUnique
public import SingleControl.PulseEntropy

/-!
# The moment of an arbitrary pulse shape

The cell used below exists for every real parameter. The value of the moment
does not depend on the particular choice of a representative of the solution.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Shape
open Set Real
variable {b : ℝ → ℝ} (hb : Shape b)

/-- First moment of the solution with imposed wall value b. -/
def M (r : ℝ) : ℝ := (hb.cells r).moment

theorem moment_eq {r : ℝ} (c : Cell b r) : c.moment = hb.M r :=
  c.moment_unique (hb.cells r) hb

theorem continuous_M : Continuous hb.M :=
  Cell.moment_continuous hb.cells hb

theorem M_zero : hb.M 0 = 0 := (hb.cells 0).moment_zero hb

theorem M_sign (hne : b ≠ 0) {r : ℝ} (hr : r ≠ 0) : r * hb.M r < 0 :=
  (hb.cells r).moment_sign hb hne hr

theorem M_neg (r : ℝ) : hb.neg.M r = -hb.M (-r) :=
  Cell.sign_reversal hb (hb.cells (-r)) (hb.neg.cells r)

theorem bounded_cells {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |r| ≤ R →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |(hb.cells r).H t z| ≤ K * exp (-z) ∧ |(hb.cells r).Hz t z| ≤ K * exp (-z) := by
  obtain ⟨K,hK,he⟩ := Cell.bounded_parameters hb.smooth hR
  exact ⟨K,hK,fun r hr => he r hr (hb.cells r)⟩

end SingleControl.Pulse.Shape
