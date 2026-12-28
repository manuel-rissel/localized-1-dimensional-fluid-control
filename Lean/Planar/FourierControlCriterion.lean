module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Dimension

/-! # Corollary 6.4 for finite real Fourier controls

Both phases are independent control directions. Sign symmetry can be dropped
because the real cosine and sine velocities at the negative frequency are
respectively the negative and the positive of those at the original frequency.
-/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Planar.Fourier Planar.FourierInteraction

/-- The arithmetic condition, local saturation in H¹, and approximate control
with exact observations in every nonnegative integral order are equivalent. -/
theorem fourier_control_criterion {Z : Set Freq} [Fintype Z] (hz : ∀ k ∈ Z, k ≠ 0) :
    (Lattice Z ↔ LocallySaturating (Modes.hull phases Z)) ∧
    (LocallySaturating (Modes.hull phases Z) ↔ FiniteControls.Controls (profiles Z)) := by
  have ha : Lattice Z ↔ LocallySaturating (Modes.hull phases Z) :=
    ⟨local_of_lattice hz, lattice_of_local hz⟩
  exact ⟨ha,ha.symm.trans (lattice_iff_controls hz)⟩

/-- The version with the hypotheses and the two explicit lattice tests of the paper. -/
theorem fourier_control_criterion_symmetric (Z : Set Freq) (hf : Z.Finite)
    (hz : ∀ k ∈ Z, k ≠ 0) :
    (∀ k ∈ Z, -k ∈ Z) →
    letI := hf.fintype
    ((AddSubgroup.closure Z = ⊤ ∧ ∃ k ∈ Z, ∃ l ∈ Z, lenSq k ≠ lenSq l) ↔
        LocallySaturating (Modes.hull phases Z)) ∧
    (LocallySaturating (Modes.hull phases Z) ↔ FiniteControls.Controls (profiles Z)) := by
  intro _
  let _ := hf.fintype
  exact fourier_control_criterion hz

end Planar.FourierControl
