module

public import SingleControl.Theorems.CountingWall
public import SingleControl.Theorems.CountingPeriodicRank

/-! # Section 6. Local saturation outside a finite set

The bounded-domain conclusions are `Counting.bounded` and
`Counting.bounded_moments`. The statements below give the torus
count and close the argument for the generated velocity spaces.
-/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set FlowAnalysis ControlFoundations
open RealSmoothSobolev (SmoothField realize)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open Energy.Torus (space)
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}
  {H : Submodule ℝ SmoothField}

/-- From a single saturated disk to the global quotient bound, the exceptional
point count and the polynomial argument on the periodic lift. -/
theorem torus (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    let M := periodicVorticities hm E
    let r := Module.finrank ℝ (periodicL2 ⧸ M)
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ r ≤ 4 ∧
      (exceptionalTorus E).Finite ∧ (exceptionalTorus E).ncard ≤ 2*r ∧
      M = ⊤ ∧ (strong m).topologicalClosure ≤ E := by
  obtain ⟨hf,hr⟩ := periodic_rank hm hc hs hz hl
  obtain ⟨he,hn⟩ := torus_count hm hc hs hz
  exact ⟨hf,hr,he,hn,periodic hm hc hs hz⟩

/-- For a generated space, the remaining phase-space inclusion gives equality. -/
theorem torus_generated (hm : m ≤ 1) (hH : H ≤ (strong m).comap (realize m))
    (hl : Energy.Torus.Local m (space m k H)) :
    space m k H = (strong m).topologicalClosure := by
  obtain ⟨_,hc,hs⟩ := Energy.Torus.admissible_space m k H
  exact le_antisymm (Energy.Torus.le_phase hH)
    (torus hm hc hs (Energy.Torus.mean_zero hH) hl).2.2.2.2.2

end SingleControl.Counting
