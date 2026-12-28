module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

/-!
# Differentiating a radial vortex in a Euclidean chart

The chain and product rules give the velocity derivatives, including
the value at the centre. Integration of the radial coefficient gives a
scalar potential for the convective term in the same chart.
-/

namespace FlowAnalysis.Radial

/-- First component of `b (x²+y²) J(x,y)`, with `J(x,y)=(-y,x)`. -/
def radialX (b : ℝ → ℝ) (x y : ℝ) : ℝ := -b (x ^ 2 + y ^ 2) * y

/-- Second component of the same vector field. -/
def radialY (b : ℝ → ℝ) (x y : ℝ) : ℝ := b (x ^ 2 + y ^ 2) * x

private theorem radiusX_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)

private theorem radiusY_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
  simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)

/-- The genuine derivative `∂ₓ v₁ = -2xy b'(x²+y²)`. -/
theorem radialX_hasDerivAt_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun t => radialX b t y)
      (-2 * x * y * deriv b (x ^ 2 + y ^ 2)) x := by
  have h := ((hb.hasDerivAt.comp x (radiusX_hasDerivAt x y)).neg).mul_const y
  convert h using 1 <;> try rfl
  ring

/-- The genuine derivative `∂ᵧ v₁ = -b(x²+y²)-2y² b'(x²+y²)`. -/
theorem radialX_hasDerivAt_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun t => radialX b x t)
      (-b (x ^ 2 + y ^ 2) - 2 * y ^ 2 * deriv b (x ^ 2 + y ^ 2)) y := by
  have h := ((hb.hasDerivAt.comp y (radiusY_hasDerivAt x y)).neg).mul
    (hasDerivAt_id y)
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, id_eq, Pi.neg_apply]
  ring

/-- The genuine derivative `∂ₓ v₂ = b(x²+y²)+2x² b'(x²+y²)`. -/
theorem radialY_hasDerivAt_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun t => radialY b t y)
      (b (x ^ 2 + y ^ 2) + 2 * x ^ 2 * deriv b (x ^ 2 + y ^ 2)) x := by
  have h := (hb.hasDerivAt.comp x (radiusX_hasDerivAt x y)).mul
    (hasDerivAt_id x)
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, id_eq]
  ring

/-- The genuine derivative `∂ᵧ v₂ = 2xy b'(x²+y²)`. -/
theorem radialY_hasDerivAt_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun t => radialY b x t)
      (2 * x * y * deriv b (x ^ 2 + y ^ 2)) y := by
  have h := (hb.hasDerivAt.comp y (radiusY_hasDerivAt x y)).mul_const x
  convert h using 1 <;> try rfl
  ring

/-- The coordinate divergence of a differentiable radial vortex is zero. -/
theorem radial_divergence_zero {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    deriv (fun t => radialX b t y) x +
      deriv (fun t => radialY b x t) y = 0 := by
  rw [(radialX_hasDerivAt_x hb).deriv, (radialY_hasDerivAt_y hb).deriv]
  ring

/-- First coordinate of `(v · ∇)v = -b(x²+y²)² (x,y)`. -/
theorem radial_convection_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    radialX b x y * deriv (fun t => radialX b t y) x +
      radialY b x y * deriv (fun t => radialX b x t) y =
      -(b (x ^ 2 + y ^ 2)) ^ 2 * x := by
  rw [(radialX_hasDerivAt_x hb).deriv, (radialX_hasDerivAt_y hb).deriv]
  simp only [radialX, radialY]
  ring

/-- Second coordinate of the same convection identity. -/
theorem radial_convection_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    radialX b x y * deriv (fun t => radialY b t y) x +
      radialY b x y * deriv (fun t => radialY b x t) y =
      -(b (x ^ 2 + y ^ 2)) ^ 2 * y := by
  rw [(radialY_hasDerivAt_x hb).deriv, (radialY_hasDerivAt_y hb).deriv]
  simp only [radialX, radialY]
  ring

/-- Both coordinate identities together, using genuine partial derivatives. -/
theorem radial_convection {b : ℝ → ℝ} {x y : ℝ}
    (hb : DifferentiableAt ℝ b (x ^ 2 + y ^ 2)) :
    (radialX b x y * deriv (fun t => radialX b t y) x +
        radialY b x y * deriv (fun t => radialX b x t) y,
      radialX b x y * deriv (fun t => radialY b t y) x +
        radialY b x y * deriv (fun t => radialY b x t) y) =
      (-(b (x ^ 2 + y ^ 2)) ^ 2 * x,
       -(b (x ^ 2 + y ^ 2)) ^ 2 * y) := by
  exact Prod.ext (radial_convection_x hb) (radial_convection_y hb)


/-!
## Actual second derivatives and the Laplacian

Global differentiability of `b` is used to identify the first partial derivative
as a function in a neighborhood of the point.  Only differentiability of `deriv b`
at `x²+y²` is needed for the second differentiation at the chosen point.
-/

/-- The second `x` derivative of the first vortex component. -/
theorem radialX_second_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialX b u y) t) x =
      -(2 * deriv b (x ^ 2 + y ^ 2) +
        4 * x ^ 2 * deriv (deriv b) (x ^ 2 + y ^ 2)) * y := by
  have hident : (fun t => deriv (fun u => radialX b u y) t) =
      (fun t => -2 * t * y * deriv b (t ^ 2 + y ^ 2)) := by
    funext t
    exact (radialX_hasDerivAt_x (hb (t ^ 2 + y ^ 2))).deriv
  rw [hident]
  have hlin := ((hasDerivAt_id x).const_mul (-2 : ℝ)).mul_const y
  have hcomp := hb'.hasDerivAt.comp x (radiusX_hasDerivAt x y)
  convert (hlin.mul hcomp).deriv using 1 <;> try rfl
  simp only [Function.comp_apply, id_eq]
  ring

/-- The second `y` derivative of the first vortex component. -/
theorem radialX_second_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialX b x u) t) y =
      -6 * y * deriv b (x ^ 2 + y ^ 2) -
        4 * y ^ 3 * deriv (deriv b) (x ^ 2 + y ^ 2) := by
  have hident : (fun t => deriv (fun u => radialX b x u) t) =
      (fun t => -b (x ^ 2 + t ^ 2) - 2 * t ^ 2 * deriv b (x ^ 2 + t ^ 2)) := by
    funext t
    exact (radialX_hasDerivAt_y (hb (x ^ 2 + t ^ 2))).deriv
  rw [hident]
  have hbase := (hb (x ^ 2 + y ^ 2)).hasDerivAt.comp y (radiusY_hasDerivAt x y)
  have hcoef := (hasDerivAt_pow 2 y).const_mul (2 : ℝ)
  have hcomp := hb'.hasDerivAt.comp y (radiusY_hasDerivAt x y)
  convert (hbase.neg.sub (hcoef.mul hcomp)).deriv using 1 <;> try rfl
  simp only [Function.comp_apply]
  ring

/-- The second `x` derivative of the second vortex component. -/
theorem radialY_second_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialY b u y) t) x =
      6 * x * deriv b (x ^ 2 + y ^ 2) +
        4 * x ^ 3 * deriv (deriv b) (x ^ 2 + y ^ 2) := by
  have hident : (fun t => deriv (fun u => radialY b u y) t) =
      (fun t => b (t ^ 2 + y ^ 2) + 2 * t ^ 2 * deriv b (t ^ 2 + y ^ 2)) := by
    funext t
    exact (radialY_hasDerivAt_x (hb (t ^ 2 + y ^ 2))).deriv
  rw [hident]
  have hbase := (hb (x ^ 2 + y ^ 2)).hasDerivAt.comp x (radiusX_hasDerivAt x y)
  have hcoef := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
  have hcomp := hb'.hasDerivAt.comp x (radiusX_hasDerivAt x y)
  convert (hbase.add (hcoef.mul hcomp)).deriv using 1 <;> try rfl
  simp only [Function.comp_apply]
  ring

/-- The second `y` derivative of the second vortex component. -/
theorem radialY_second_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialY b x u) t) y =
      (2 * deriv b (x ^ 2 + y ^ 2) +
        4 * y ^ 2 * deriv (deriv b) (x ^ 2 + y ^ 2)) * x := by
  have hident : (fun t => deriv (fun u => radialY b x u) t) =
      (fun t => 2 * x * t * deriv b (x ^ 2 + t ^ 2)) := by
    funext t
    exact (radialY_hasDerivAt_y (hb (x ^ 2 + t ^ 2))).deriv
  rw [hident]
  have hlin := (hasDerivAt_id y).const_mul (2 * x)
  have hcomp := hb'.hasDerivAt.comp y (radiusY_hasDerivAt x y)
  convert (hlin.mul hcomp).deriv using 1 <;> try rfl
  simp only [Function.comp_apply, id_eq]
  ring

/-- First component of `Δ(b(q) J(x,y)) = (8b'(q)+4q b''(q)) J(x,y)`. -/
theorem radial_laplacian_x {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialX b u y) t) x +
      deriv (fun t => deriv (fun u => radialX b x u) t) y =
      -(8 * deriv b (x ^ 2 + y ^ 2) +
        4 * (x ^ 2 + y ^ 2) * deriv (deriv b) (x ^ 2 + y ^ 2)) * y := by
  rw [radialX_second_x hb hb', radialX_second_y hb hb']
  ring

/-- Second component of the radial-vector Laplacian formula. -/
theorem radial_laplacian_y {b : ℝ → ℝ} {x y : ℝ}
    (hb : Differentiable ℝ b)
    (hb' : DifferentiableAt ℝ (deriv b) (x ^ 2 + y ^ 2)) :
    deriv (fun t => deriv (fun u => radialY b u y) t) x +
      deriv (fun t => deriv (fun u => radialY b x u) t) y =
      (8 * deriv b (x ^ 2 + y ^ 2) +
        4 * (x ^ 2 + y ^ 2) * deriv (deriv b) (x ^ 2 + y ^ 2)) * x := by
  rw [radialY_second_x hb hb', radialY_second_y hb hb']
  ring


/-!
## A genuine integral potential

The potential is defined in the plane before periodic extension.  Its derivative follows from Mathlib's fundamental theorem
of calculus, with integrability and measurability discharged by continuity.
-/

/-- The chart potential, with arbitrary finite upper endpoint `L`. -/
noncomputable def radialPotential (b : ℝ → ℝ) (L q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in q..L, (b t) ^ 2

/-- Differentiation of the actual integral defining the radial potential. -/
theorem radialPotential_hasDerivAt {b : ℝ → ℝ} (hb : Continuous b) (L q : ℝ) :
    HasDerivAt (radialPotential b L) (-(b q) ^ 2 / 2) q := by
  have hc : Continuous (fun t => (b t) ^ 2) := hb.pow 2
  have hi := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable q L)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert hi.const_mul (1 / 2 : ℝ) using 1 <;> try rfl
  ring

/-- The `x` derivative of the genuine radial potential in the plane. -/
theorem radialPotential_hasDerivAt_x {b : ℝ → ℝ} (hb : Continuous b)
    (L x y : ℝ) :
    HasDerivAt (fun t => radialPotential b L (t ^ 2 + y ^ 2))
      (-(b (x ^ 2 + y ^ 2)) ^ 2 * x) x := by
  have h := (radialPotential_hasDerivAt hb L (x ^ 2 + y ^ 2)).comp x
    (radiusX_hasDerivAt x y)
  convert h using 1 <;> try rfl
  ring

/-- The `y` derivative of the genuine radial potential in the plane. -/
theorem radialPotential_hasDerivAt_y {b : ℝ → ℝ} (hb : Continuous b)
    (L x y : ℝ) :
    HasDerivAt (fun t => radialPotential b L (x ^ 2 + t ^ 2))
      (-(b (x ^ 2 + y ^ 2)) ^ 2 * y) y := by
  have h := (radialPotential_hasDerivAt hb L (x ^ 2 + y ^ 2)).comp y
    (radiusY_hasDerivAt x y)
  convert h using 1 <;> try rfl
  ring

/-- The convective derivative is the gradient of an explicitly defined integral,
not merely an abstract vector with the expected coordinate values. -/
theorem radial_convection_is_gradient {b : ℝ → ℝ} (hb : Differentiable ℝ b)
    (L x y : ℝ) :
    (radialX b x y * deriv (fun t => radialX b t y) x +
        radialY b x y * deriv (fun t => radialX b x t) y,
      radialX b x y * deriv (fun t => radialY b t y) x +
        radialY b x y * deriv (fun t => radialY b x t) y) =
    (deriv (fun t => radialPotential b L (t ^ 2 + y ^ 2)) x,
     deriv (fun t => radialPotential b L (x ^ 2 + t ^ 2)) y) := by
  rw [(radialPotential_hasDerivAt_x hb.continuous L x y).deriv,
    (radialPotential_hasDerivAt_y hb.continuous L x y).deriv]
  exact radial_convection (hb (x ^ 2 + y ^ 2))

/-- The vortex satisfies the stationary Euler balance with pressure equal to
the negative integral potential, at every point of the Euclidean chart. -/
theorem radial_stationary_euler {b : ℝ → ℝ} (hb : Differentiable ℝ b)
    (L x y : ℝ) :
    (radialX b x y * deriv (fun t => radialX b t y) x +
        radialY b x y * deriv (fun t => radialX b x t) y +
        deriv (fun t => -radialPotential b L (t ^ 2 + y ^ 2)) x,
      radialX b x y * deriv (fun t => radialY b t y) x +
        radialY b x y * deriv (fun t => radialY b x t) y +
        deriv (fun t => -radialPotential b L (x ^ 2 + t ^ 2)) y) = (0, 0) := by
  have hx : deriv (fun t => -radialPotential b L (t ^ 2 + y ^ 2)) x =
      -(-(b (x ^ 2 + y ^ 2)) ^ 2 * x) := by
    exact (radialPotential_hasDerivAt_x hb.continuous L x y).neg.deriv
  have hy : deriv (fun t => -radialPotential b L (x ^ 2 + t ^ 2)) y =
      -(-(b (x ^ 2 + y ^ 2)) ^ 2 * y) := by
    exact (radialPotential_hasDerivAt_y hb.continuous L x y).neg.deriv
  rw [hx, hy, radial_convection_x (hb (x ^ 2 + y ^ 2)),
    radial_convection_y (hb (x ^ 2 + y ^ 2))]
  simp

end FlowAnalysis.Radial
