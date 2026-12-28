module
public import SingleControl.SeparateCollarJet
public import SingleControl.Poisson

/-! # Identifying the collar test with the signed physical commutator -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket
open scoped ContDiff

variable {f g : Plane → ℝ}

theorem physicalPoisson_eq (f g : Plane → ℝ) :
    physicalPoisson f g = poisson f g := rfl

/-- Both individual fields have a minus sign. Their commutator has the
positive Hamiltonian sign, with the order of the factors unchanged. -/
theorem negative_bracket (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Bracket.commutator (-Extension.field f) (-Extension.field g) x =
      Extension.field (poisson f g) x := by
  rw [← poisson_field (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  simp [Bracket.commutator,fderiv_neg]

end SingleControl.Separate
