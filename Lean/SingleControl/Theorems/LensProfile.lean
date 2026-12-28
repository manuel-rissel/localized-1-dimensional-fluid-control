module
public import SingleControl.Theorems.LensBound
public import SingleControl.InteriorFormula
public import Planar.Overlap.Pairing

/-! # The normalized convolution written with the radial angular speed -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

open FlowAnalysis.Cutoff (smallW seedCoefficient seedCoefficient_formula theta_formula)
open SingleControl.Interior (Λ bump Z J)

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

def tensorSquare (p : Plane) : Entry → ℝ
  | .nn => p.1^2
  | .ee => p.2^2
  | .ne => p.1*p.2

theorem projection_eq (p : Plane) : projection p = tensorSquare (J p) := by
  funext j
  cases j <;> simp [projection,tensorSquare,J,mul_comm]

theorem seed_eq (hs : 0 < s) (p : Plane) :
    seedCoefficient s (Planar.Overlap.sq p) = bump s (Real.sqrt (Planar.Overlap.sq p)) := by
  have hp : 0 ≤ Planar.Overlap.sq p := by unfold Planar.Overlap.sq; positivity
  rw [seedCoefficient_formula hs,theta_formula,bump,Real.sq_sqrt hp]
  rfl

theorem vortex_eq (hs : 0 < s) (p : Plane) : vortex s p = Z p (bump s) := by
  funext x
  change (-seedCoefficient s (Planar.Overlap.sq (x-p)) * (x-p).2,
    seedCoefficient s (Planar.Overlap.sq (x-p)) * (x-p).1) = _
  rw [seed_eq hs,Z]
  simp only [J,Prod.smul_mk,smul_eq_mul,neg_mul,mul_neg]
  rfl

def radialWeight (s : ℝ) (n : Plane) (t : ℝ) (p : Plane) :=
  bump s (Real.sqrt (Planar.Overlap.sq (p-t • n))) *
    bump s (Real.sqrt (Planar.Overlap.sq (p+t • n)))

theorem weight_eq (hs : 0 < s) (n : Plane) (t : ℝ) :
    weight s n t = radialWeight s n t := by
  funext p
  rw [weight,radialWeight,seed_eq hs,seed_eq hs]

theorem mixed_eq (hs : 0 < s) (n : Plane) (t : ℝ) (j : Entry) (x : Plane) :
    mixed s n t j x = 2 * radialWeight s n t x *
      (tensorSquare (J x) j - t^2 * tensorSquare (J n) j) := by
  rw [mixed_formula,weight_eq hs,projection_eq,projection_eq]

/-- No domain constant is used. A compactly supported smooth test on a
disk is understood as its smooth zero extension to the plane. -/
theorem profile_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    0 < (∫ p, radialWeight s n t p) ∧
    h2Distance (fun j x => -(∫ y, φ y * mixed s n t j (x-y)) /
      (2*t^2*(∫ p, radialWeight s n t p))) (fun j x => φ x * tensorSquare (J n) j) ≤
      radius s t * h2Gradient φ + radius s t^2/t^2 * h2Norm φ := by
  rw [← weight_eq (ht.trans hts),← projection_eq]
  exact ⟨mass_pos hn ht hts,convolution_bound hn ht hts hφ hc⟩

end SingleControl.Theorems.Lens
