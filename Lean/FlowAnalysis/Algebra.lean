module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Algebraic identities for localized Navier--Stokes control

This file verifies the algebraic identities specified below.  In particular, a
matrix named `A` in the coordinate calculations represents a first derivative
matrix, but the calculation itself is valid for *every* real matrix.  The
radial section also proves an actual Fréchet derivative from a scalar
derivative hypothesis.  None of these theorems establishes the PDE solution
theory, Sobolev estimates, localization, or a controllability theorem.
-/

namespace FlowAnalysis.Algebra

open scoped Matrix

section Bilinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The diagonal of a bilinear map evaluated on a repeated argument. -/
def diagonal (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (v : E) : E := B v v

/-- The symmetric interaction of two fields. -/
def mixed (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (v w : E) : E := B v w + B w v

theorem diagonal_add (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (v w : E) :
    diagonal B (v + w) = diagonal B v + mixed B v w + diagonal B w := by
  simp only [diagonal, mixed, map_add, LinearMap.add_apply]
  abel

theorem diagonal_sub (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (v w : E) :
    diagonal B (v - w) = diagonal B v - mixed B v w + diagonal B w := by
  simp only [diagonal, mixed, map_sub, LinearMap.sub_apply]
  abel

theorem diagonal_smul (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (a : ℝ) (v : E) :
    diagonal B (a • v) = a ^ 2 • diagonal B v := by
  simp [diagonal, map_smul, smul_smul, pow_two]

/-- The sum of two stationary directions produces their mixed term. -/
theorem stationary_plus (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (h k : E)
    (hh : diagonal B h = 0) (hk : diagonal B k = 0) :
    diagonal B (h + k) = mixed B h k := by
  rw [diagonal_add, hh, hk]
  simp

/-- Taking the difference reverses the sign of the mixed term. -/
theorem stationary_minus (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (h k : E)
    (hh : diagonal B h = 0) (hk : diagonal B k = 0) :
    diagonal B (h - k) = -mixed B h k := by
  rw [diagonal_sub, hh, hk]
  simp

/-- The positive-amplitude choice for a quadratic pulse. -/
theorem positive_mixed_pulse (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (h k : E)
    (hh : diagonal B h = 0) (hk : diagonal B k = 0)
    (a : ℝ) (ha : 0 ≤ a) :
    -diagonal B (Real.sqrt a • (h - k)) = a • mixed B h k := by
  rw [diagonal_smul, stationary_minus B h k hh hk, Real.sq_sqrt ha]
  simp

/-- The negative-amplitude choice for a quadratic pulse. -/
theorem negative_mixed_pulse (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (h k : E)
    (hh : diagonal B h = 0) (hk : diagonal B k = 0)
    (a : ℝ) (ha : a ≤ 0) :
    -diagonal B (Real.sqrt (-a) • (h + k)) = a • mixed B h k := by
  rw [diagonal_smul, stationary_plus B h k hh hk,
    Real.sq_sqrt (neg_nonneg.mpr ha)]
  simp

/-- Every signed mixed direction is a negative quadratic diagonal of a vector
in the span of the two stationary vectors.  This is an algebraic statement,
not the claim that the shifted free evolution has this limiting increment. -/
theorem signed_mixed_representation (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (h k : E)
    (hh : diagonal B h = 0) (hk : diagonal B k = 0) (a : ℝ) :
    ∃ c d : ℝ, -diagonal B (c • h + d • k) = a • mixed B h k := by
  by_cases ha : 0 ≤ a
  · refine ⟨Real.sqrt a, -Real.sqrt a, ?_⟩
    simpa [smul_sub, sub_eq_add_neg] using positive_mixed_pulse B h k hh hk a ha
  · refine ⟨Real.sqrt (-a), Real.sqrt (-a), ?_⟩
    simpa [smul_add] using negative_mixed_pulse B h k hh hk a (le_of_not_ge ha)

/-- The exact expansion before division by the hydrodynamic scale.

For the rescaled remainder, multiply the physical
equation by `δ²` and substitute `δ u = U + δ v`.  The left side below is
exactly the resulting residual, with `Ut` and `vr` standing for time
derivatives.  The theorem is valid for every real `δ`; passing to the
remainder equation requires `δ ≠ 0`, and passing to the limit requires the
separate analytic estimates which are not proved here. -/
theorem hydrodynamic_polynomial_residual
    (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (δ ν : ℝ) (U Ut v vr g : E) :
    (Ut + δ • vr + (δ * ν) • A (U + δ • v) + diagonal B (U + δ • v))
      - (Ut + diagonal B U + δ • (ν • A U + g))
      = δ • (vr + mixed B U v + δ • (ν • A v) + δ • diagonal B v - g) := by
  simp only [diagonal, mixed, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

/-- The quadratic-pulse expansion in the scaled equation.
This checks the algebra with `σ = sqrt δ`; it asserts no convergence. -/
theorem quadratic_pulse_polynomial_residual
    (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (σ ν : ℝ) (ζ w wr : E) :
    wr + (σ * ν) • A (ζ + σ • w) + diagonal B (ζ + σ • w)
      = wr + σ • mixed B ζ w + σ ^ 2 • (ν • A w)
          + σ ^ 2 • diagonal B w + diagonal B ζ + σ • (ν • A ζ) := by
  simp only [diagonal, mixed, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

end Bilinear

abbrev Vec2 := Fin 2 → ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Counterclockwise quarter turn. -/
def J (v : Vec2) : Vec2 := ![-v 1, v 0]

/-- Curl encoded by a first derivative matrix `A i j = ∂ⱼ Uᵢ`. -/
def matrixCurl (A : Mat2) : ℝ := A 1 0 - A 0 1

theorem J_J (v : Vec2) : J (J v) = -v := by
  ext i
  fin_cases i <;> simp [J]

theorem dot_J_self (v : Vec2) : v ⬝ᵥ J v = 0 := by
  simp [dotProduct, Fin.sum_univ_two, J]
  ring

/-- The skew part is precisely curl times `J`. -/
theorem skew_part_mulVec (A : Mat2) (p : Vec2) :
    (A - A.transpose) *ᵥ p = matrixCurl A • J p := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCurl, J]
  all_goals ring

/-- Coordinate algebra of the two-dimensional convection identity.
For an actual vector field, `A.transpose *ᵥ u` is the
gradient of half its squared norm; that chain-rule identification is separate. -/
theorem convection_gradient_curl (A : Mat2) (u : Vec2) :
    A *ᵥ u = A.transpose *ᵥ u + matrixCurl A • J u := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCurl, J] <;> ring

/-- Coordinate calculation for the gradient commutator.
`H` represents the symmetric Hessian of the scalar potential.  Equality of
mixed partials, existence of these derivatives, and the Helmholtz
decomposition are not consequences of this algebraic theorem. -/
theorem gradient_transport_commutator
    (A H : Mat2) (U gradp gradpt : Vec2) (hH : H.transpose = H) :
    gradpt + H *ᵥ U + A *ᵥ gradp
      = gradpt + A.transpose *ᵥ gradp + H.transpose *ᵥ U
          + (A - A.transpose) *ᵥ gradp := by
  rw [hH]
  ext i
  fin_cases i <;>
    simp <;> ring

/-- The value of a radial vortex at a point, when `b` is its radial coefficient. -/
def radialValue (b : ℝ) (y : Vec2) : Vec2 := b • J y

/-- The Jacobian given by the chain and product rules for `b(|y|²) J y`.
Here `b` and `b'` are the values of the coefficient and its derivative at
`|y|²`.  This definition is an explicit first-order jet, not a proof that a
particular cutoff is differentiable. -/
def radialJacobian (b b' : ℝ) (y : Vec2) : Mat2 :=
  !![-2 * b' * y 0 * y 1, -b - 2 * b' * (y 1) ^ 2;
      b + 2 * b' * (y 0) ^ 2, 2 * b' * y 0 * y 1]

/-- Divergence cancellation for a radial vortex, at the first-jet level. -/
theorem radial_trace_zero (b b' : ℝ) (y : Vec2) :
    Matrix.trace (radialJacobian b b' y) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, radialJacobian]

/-- Radial convection after the chain-rule Jacobian is supplied. -/
theorem radial_convective_identity (b b' : ℝ) (y : Vec2) :
    radialJacobian b b' y *ᵥ radialValue b y = -(b ^ 2) • y := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, radialJacobian,
      radialValue, J] <;> ring

/-- Squared Euclidean radius, written explicitly in the two coordinates. -/
def radiusSquared (y : Vec2) : ℝ := (y 0) ^ 2 + (y 1) ^ 2

/-- The actual radial vector field, rather than its first-order jet. -/
def radialField (b : ℝ → ℝ) (y : Vec2) : Vec2 :=
  radialValue (b (radiusSquared y)) y

noncomputable def quarterTurnCLM : Vec2 →L[ℝ] Vec2 :=
  ContinuousLinearMap.pi ![-ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]

theorem quarterTurnCLM_apply (y : Vec2) : quarterTurnCLM y = J y := by
  ext i
  fin_cases i <;> simp [quarterTurnCLM, J]

noncomputable def radiusDifferential (y : Vec2) : Vec2 →L[ℝ] ℝ :=
  (2 * y 0) • ContinuousLinearMap.proj 0
    + (2 * y 1) • ContinuousLinearMap.proj 1

theorem radiusSquared_hasFDerivAt (y : Vec2) :
    HasFDerivAt radiusSquared (radiusDifferential y) y := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y
  change HasFDerivAt (fun z : Vec2 => z 0 ^ 2 + z 1 ^ 2) (radiusDifferential y) y
  simpa [radiusDifferential, Pi.add_def] using (h0.pow 2).add (h1.pow 2)

noncomputable def radialDifferential (b b' : ℝ) (y : Vec2) : Vec2 →L[ℝ] Vec2 :=
  b • quarterTurnCLM + (b' • radiusDifferential y).smulRight (J y)

/-- The genuine chain/product-rule computation for the radial vortex.
This requires only the scalar derivative at the relevant radius. -/
theorem radialField_hasFDerivAt (b : ℝ → ℝ) (b' : ℝ) (y : Vec2)
    (hb : HasDerivAt b b' (radiusSquared y)) :
    HasFDerivAt (radialField b)
      (radialDifferential (b (radiusSquared y)) b' y) y := by
  have hq := radiusSquared_hasFDerivAt y
  have hc := hb.comp_hasFDerivAt y hq
  have hj : HasFDerivAt J quarterTurnCLM y := by
    have heq : (quarterTurnCLM : Vec2 → Vec2) = J := funext quarterTurnCLM_apply
    rw [← heq]
    exact quarterTurnCLM.hasFDerivAt
  change HasFDerivAt (fun z => b (radiusSquared z) • J z)
    (radialDifferential (b (radiusSquared y)) b' y) y
  simpa only [Function.comp_apply, radialDifferential]
    using hc.fun_smul hj

/-- Identification of the actual derivative with the displayed Jacobian. -/
theorem radialDifferential_apply (b b' : ℝ) (y w : Vec2) :
    radialDifferential b b' y w = radialJacobian b b' y *ᵥ w := by
  ext i
  fin_cases i <;>
    simp [radialDifferential, radiusDifferential, quarterTurnCLM_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, radialJacobian, J] <;> ring

/-- Radial convection expressed by the Fréchet derivative.
The gradient-potential representation and application of the torus Leray
projection are separate analytic statements. -/
theorem radialField_convection (b : ℝ → ℝ) (b' : ℝ) (y : Vec2)
    (hb : HasDerivAt b b' (radiusSquared y)) :
    fderiv ℝ (radialField b) y (radialField b y)
      = -(b (radiusSquared y) ^ 2) • y := by
  rw [(radialField_hasFDerivAt b b' y hb).fderiv, radialDifferential_apply]
  exact radial_convective_identity (b (radiusSquared y)) b' y

/-- First constant-core difference. -/
theorem second_center_difference (a : ℝ) (x : Vec2) :
    J (x - ![0, a]) - J x = ![a, 0] := by
  ext i
  fin_cases i <;> simp [J]

/-- Second constant-core difference. -/
theorem first_center_difference (a : ℝ) (x : Vec2) :
    J (x - ![a, 0]) - J x = ![0, -a] := by
  ext i
  fin_cases i <;> simp [J]

/-- The linear combination is the prescribed constant vector on
the common core.  Equality of the cutoffs with one on that core is separate. -/
theorem constant_core_combination (a : ℝ) (ha : a ≠ 0) (x z : Vec2) :
    (z 0 / a) • (J (x - ![0, a]) - J x)
      - (z 1 / a) • (J (x - ![a, 0]) - J x) = z := by
  rw [second_center_difference, first_center_difference]
  ext i
  fin_cases i <;> simp [ha]

/-- We use the convention `(v ⊗ w)ᵢⱼ = vᵢ wⱼ`. -/
def outer (v w : Vec2) : Mat2 := fun i j => v i * w j

/-- The four entries of the mixed tensor on the overlap. -/
theorem overlap_stress_entries (bm bp ξ ζ d : ℝ) :
    let wm : Vec2 := bm • ![-ζ, ξ + d / 2]
    let wp : Vec2 := bp • ![-ζ, ξ - d / 2]
    outer wm wp + outer wp wm
      = !![2 * bm * bp * ζ ^ 2, -2 * bm * bp * ξ * ζ;
          -2 * bm * bp * ξ * ζ, 2 * bm * bp * (ξ ^ 2 - d ^ 2 / 4)] := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer] <;> ring

/-- Spanning the symmetric matrices by three rank-one tensors. -/
theorem symmetric_rank_one_spanning (p q r : ℝ) :
    (!![p, r; r, q] : Mat2)
      = (p - r) • outer ![1, 0] ![1, 0]
        + (q - r) • outer ![0, 1] ![0, 1]
        + r • outer ![1, 1] ![1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer]

/-- The same spanning identity using unit directions. -/
theorem symmetric_rank_one_spanning_normalized (p q r : ℝ) :
    let e : Vec2 := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    (!![p, r; r, q] : Mat2)
      = (p - r) • outer ![1, 0] ![1, 0]
        + (q - r) • outer ![0, 1] ![0, 1]
        + (2 * r) • outer e e := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ (0 : ℝ) := by nlinarith
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer]
  all_goals field_simp [hn]
  all_goals simp only [hs]
  all_goals ring

/-- A strictly positive vortex moment removes the
rotation coefficient once the pairing calculation has been established. -/
theorem positive_moment_kills_rotation (β moment : ℝ)
    (hpos : 0 < moment) (hpair : β * moment = 0) : β = 0 := by
  exact (mul_eq_zero.mp hpair).resolve_right (ne_of_gt hpos)

end FlowAnalysis.Algebra
