module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Cutoff
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Actual moments of the compact seed vortex

The angular moment used to remove a local rotational annihilator is
strictly positive for the explicit cutoff vortex. Compact support gives
integrability. The zero linear moment follows from the actual oddness identity.
This does not prove distributional rigidity or identify the planar integrals
with integrals of a torus chart extension.
-/

open MeasureTheory

namespace FlowAnalysis.VortexMoments

abbrev Plane := ℝ × ℝ

/-- The physical angular-moment density `x W₂ - y W₁`. -/
noncomputable def angularDensity (R : ℝ) (p : Plane) : ℝ :=
  p.1 * (Cutoff.smallW R p).2 - p.2 * (Cutoff.smallW R p).1

theorem angularDensity_formula (R : ℝ) (p : Plane) :
    angularDensity R p =
      Cutoff.seedCoefficient R (p.1 ^ 2 + p.2 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [angularDensity, Cutoff.smallW]
  ring

theorem angularDensity_nonneg (R : ℝ) (p : Plane) : 0 ≤ angularDensity R p := by
  rw [angularDensity_formula]
  exact mul_nonneg (Cutoff.seedCoefficient_nonneg _ _) (by positivity)

theorem angularDensity_continuous (R : ℝ) : Continuous (angularDensity R) := by
  exact (continuous_fst.mul (Cutoff.smallW_contDiff R).continuous.snd).sub
    (continuous_snd.mul (Cutoff.smallW_contDiff R).continuous.fst)

theorem angularDensity_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (angularDensity R) := by
  have hW := Cutoff.smallW_hasCompactSupport hR
  have hx : HasCompactSupport (fun p => (Cutoff.smallW R p).1) :=
    hW.comp_left (g := Prod.fst) rfl
  have hy : HasCompactSupport (fun p => (Cutoff.smallW R p).2) :=
    hW.comp_left (g := Prod.snd) rfl
  exact hy.mul_left.sub hx.mul_left

theorem angularDensity_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (angularDensity R) :=
  (angularDensity_continuous R).integrable_of_hasCompactSupport
    (angularDensity_hasCompactSupport hR)

/-- A concrete interior point witnesses strict positivity. -/
theorem angularDensity_pos_at_half_radius {R : ℝ} (hR : 0 < R) :
    0 < angularDensity R (R / 2, 0) := by
  rw [angularDensity_formula]
  apply mul_pos
  · apply Cutoff.seedCoefficient_pos
    dsimp
    nlinarith [sq_pos_of_pos hR]
  · dsimp
    positivity

/-- The positive angular moment is a theorem about the actual integral. -/
theorem angular_moment_pos {R : ℝ} (hR : 0 < R) :
    0 < ∫ p, angularDensity R p := by
  exact (angularDensity_continuous R).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (angularDensity_hasCompactSupport hR) (angularDensity_nonneg R)
    (ne_of_gt (angularDensity_pos_at_half_radius hR))

theorem seed_vortex_odd (R : ℝ) (p : Plane) :
    Cutoff.smallW R (-p) = -Cutoff.smallW R p := by
  ext <;> simp [Cutoff.smallW]

theorem seed_vortex_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (Cutoff.smallW R) :=
  (Cutoff.smallW_contDiff R).continuous.integrable_of_hasCompactSupport
    (Cutoff.smallW_hasCompactSupport hR)

/-- The actual vector integral vanishes, by invariance of Lebesgue measure
under reflection and the proved oddness of the seed vortex. -/
theorem seed_vortex_integral_zero (R : ℝ) :
    (∫ p, Cutoff.smallW R p) = 0 := by
  have h := integral_neg_eq_self (Cutoff.smallW R) (μ := (volume : Measure Plane))
  simp only [seed_vortex_odd, integral_neg] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · simp only [Prod.fst_zero]
    simp only [Prod.fst_neg] at h1
    linarith
  · simp only [Prod.snd_zero]
    simp only [Prod.snd_neg] at h2
    linarith

/-- The two scalar component integrals vanish as well. -/
theorem seed_component_integrals_zero (R : ℝ) :
    (∫ p, (Cutoff.smallW R p).1) = 0 ∧ (∫ p, (Cutoff.smallW R p).2) = 0 := by
  constructor
  · have h := integral_neg_eq_self (fun p => (Cutoff.smallW R p).1)
      (μ := (volume : Measure Plane))
    simp only [seed_vortex_odd, Prod.fst_neg, integral_neg] at h
    linarith
  · have h := integral_neg_eq_self (fun p => (Cutoff.smallW R p).2)
      (μ := (volume : Measure Plane))
    simp only [seed_vortex_odd, Prod.snd_neg, integral_neg] at h
    linarith

/-- The actual integral pairing of the vortex with the rigid vector field
`(a,b) + β Jx`; its constant part vanishes. -/
theorem rigid_pairing_integral {R : ℝ} (hR : 0 < R) (a b β : ℝ) :
    (∫ p : Plane, (a - β * p.2) * (Cutoff.smallW R p).1 +
      (b + β * p.1) * (Cutoff.smallW R p).2) =
      β * ∫ p, angularDensity R p := by
  have hx : Integrable (fun p => (Cutoff.smallW R p).1) :=
    (Cutoff.smallW_contDiff R).continuous.fst.integrable_of_hasCompactSupport
      ((Cutoff.smallW_hasCompactSupport hR).comp_left (g := Prod.fst) rfl)
  have hy : Integrable (fun p => (Cutoff.smallW R p).2) :=
    (Cutoff.smallW_contDiff R).continuous.snd.integrable_of_hasCompactSupport
      ((Cutoff.smallW_hasCompactSupport hR).comp_left (g := Prod.snd) rfl)
  have heq : (fun p : Plane => (a - β * p.2) * (Cutoff.smallW R p).1 +
      (b + β * p.1) * (Cutoff.smallW R p).2) =
      (fun p => (a * (Cutoff.smallW R p).1 + b * (Cutoff.smallW R p).2) +
        β * angularDensity R p) := by
    funext p
    dsimp [angularDensity]
    ring
  have hab : Integrable
      (fun p => a * (Cutoff.smallW R p).1 + b * (Cutoff.smallW R p).2) :=
    (hx.const_mul a).add (hy.const_mul b)
  rw [heq, integral_add hab
    ((angularDensity_integrable hR).const_mul β),
    integral_add (hx.const_mul a) (hy.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    (seed_component_integrals_zero R).1, (seed_component_integrals_zero R).2]
  ring

/-- Orthogonality of a rigid field to the actual seed vortex forces the
rotation coefficient to vanish, using the proved positive angular integral. -/
theorem rigid_pairing_zero_forces_zero_rotation {R : ℝ} (hR : 0 < R)
    (a b β : ℝ)
    (hpair : (∫ p : Plane, (a - β * p.2) * (Cutoff.smallW R p).1 +
      (b + β * p.1) * (Cutoff.smallW R p).2) = 0) : β = 0 := by
  rw [rigid_pairing_integral hR a b β] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right (ne_of_gt (angular_moment_pos hR))

end FlowAnalysis.VortexMoments
