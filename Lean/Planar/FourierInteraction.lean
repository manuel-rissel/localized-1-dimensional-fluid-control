module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierInteraction.Physical

/-!
# Equation (6.3) and the real-phase interaction rule

`fourier_mode_interaction` computes the orthogonal projection of the two Fréchet
derivatives. `fourier_mode_interaction_L2` gives the same identity using the physical
L² operator. `fourierLaw` realizes the real pair of identities on the smooth
space used by the lattice argument.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis
open RealSmoothSobolev (SmoothField)
open Complex (I)

/-- The quotient in the notation of the manuscript. -/
theorem interaction_ratio (k l : Freq) (x : Plane) :
    FourierLeray.multiplier (frequency (k + l)) (convect k l x + convect l k x) =
      (I * (wedge k l : ℂ) * ((lenSq l : ℂ) - (lenSq k : ℂ)) / (lenSq (k + l) : ℂ)) •
        mode (k + l) x := by
  rw [fourier_mode_interaction, multiplier, projected_difference]
  push_cast
  congr 1
  ring

theorem steady (k : Freq) :
    interaction (phases.cosine k) (phases.cosine k) = 0 ∧
    interaction (phases.sine k) (phases.sine k) = 0 :=
  fourierLaw.steady k

/-- On a single frequency circle the projected interaction vanishes on the
whole real span, including mixed combinations of the sine and cosine waves. -/
theorem circle {Z : Set Freq} (r : ℤ) (hz : ∀ z ∈ Z, lenSq z = r)
    {x y : SmoothField} (hx : x ∈ Modes.hull phases Z) (hy : y ∈ Modes.hull phases Z) :
    interaction x y = 0 :=
  Modes.circle_vanishes fourierLaw r hz hx hy

/-- The lattice calculation now needs only the steady interaction rule on E. -/
theorem generate {Z : Set Freq} {E : Submodule ℝ SmoothField} (rule : Modes.Rule interaction E)
    (seed : ∀ z ∈ Z, Modes.Active phases E z) (hz : ∀ z ∈ Z, z ≠ 0)
    (hgen : AddSubgroup.closure Z = ⊤)
    (hdiff : ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) :
    Modes.hull phases Set.univ ≤ E :=
  Modes.all_modes fourierLaw rule seed hz hgen hdiff

end Planar.FourierInteraction
