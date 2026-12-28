module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import FlowAnalysis.VorticityHodge

@[expose] public noncomputable section
namespace Planar.Extras.TorusCurl

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

/-- Real scalar vorticity encoded in slot 0 of the physical registry. -/
def Scalar0 (w : L2) : Prop :=
  IsReal w ∧ w 1 = 0 ∧ mean w = 0

def IsCurl (u w : L2) : Prop :=
  Scalar0 w ∧ (∀ k : ℤ × ℤ, coeff w k 0 =
      Complex.I * ((k.1 : ℂ) * coeff u k 1 - (k.2 : ℂ) * coeff u k 0)) ∧
  ∀ φ : C(Torus, ℂ), ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => φ (toTorus x)) →
    (∫ q : Torus, conj (φ q) * w 0 q ∂haar) =
      (∫ q : Torus, conj (fderiv ℝ (fun x : Plane => φ (toTorus x))
        (representative q) (direction 1)) * u 0 q ∂haar) -
      (∫ q : Torus, conj (fderiv ℝ (fun x : Plane => φ (toTorus x))
        (representative q) (direction 0)) * u 1 q ∂haar)

def Goal : Prop :=
  ∃ K : L2 →L[ℝ] L2,
    (∀ w : L2, Scalar0 w →
      Velocity (K w) ∧ mean (K w) = 0 ∧ MemHs 1 (K w) ∧ IsCurl (K w) w ∧
      (∀ k : ℤ × ℤ, k ≠ 0 →
        coeff (K w) k 0 = Complex.I * (k.2 : ℂ) / (waveSq k : ℂ) * coeff w k 0 ∧
        coeff (K w) k 1 = -Complex.I * (k.1 : ℂ) / (waveSq k : ℂ) * coeff w k 0) ∧
      hsNorm 1 (K w) ^ 2 = ordinaryL2Norm (K w) ^ 2 + ordinaryL2Norm w ^ 2) ∧
    (∀ u : L2, Velocity u → MemHs 1 u → ∃! w : L2, IsCurl u w) ∧
    (∀ u w : L2, Velocity u → MemHs 1 u → IsCurl u w →
      (mean u = 0 → K w = u) ∧
      (∀ i, ∀ᵐ q ∂haar, u i q = mean u i + K w i q)) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      (∀ w : L2, Scalar0 w → MemHs j w →
        MemHs (j+1) (K w) ∧ hsNorm (j+1) (K w) ≤ C * hsNorm j w) ∧
      (∀ u w : L2, Velocity u → MemHs (j+1) u → IsCurl u w →
        MemHs j w ∧ hsNorm j w ≤ C * hsNorm (j+1) u))

end Planar.Extras.TorusCurl
