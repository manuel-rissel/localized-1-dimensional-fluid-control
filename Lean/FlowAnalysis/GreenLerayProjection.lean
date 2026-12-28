module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicGreenFunction
public import FlowAnalysis.GlobalBackgroundForces

@[expose] public section

/-!
# The actual Leray projection constructed from the periodic Green potential

For an arbitrary compactly supported smooth real planar field h, the
convolution of the constructed periodic potential with div h manufactures
the scalar correction.  Its genuine Poisson equation follows from the
proved weak fundamental-solution identity.  The compact divergence has
zero integral by actual integration by parts.

Adding the correction's gradient to the genuine periodization of h
therefore gives a smooth periodic solenoidal field.  The existing full
Sobolev Leray projection is identified with this actual field in every
natural order.  No Helmholtz decomposition, Poisson equation, or zero
mean of h is assumed.  A zero-mean conclusion is supplied separately
when the two genuine planar component integrals of h vanish.
-/

noncomputable section

namespace FlowAnalysis.GreenLerayProjection

open Set MeasureTheory
open PhysicalStress Periodization PeriodicStationarity PeriodicVortices
open LocalCoreTransport GlobalVectorCalculus GlobalBackgroundForces
open PlanarHarmonic ScalarConvolution PeriodicGreenFunction
open TorusFourier TorusSobolev CoreTransportSobolev ActuatorMean

abbrev Plane := ℝ × ℝ

theorem divergence_hasCompactSupport {h : Plane → Plane} (hc : HasCompactSupport h) :
    HasCompactSupport (divergence h) :=
  ((compactSupport_first hc).fderiv_apply ℝ (1, 0)).add
    ((compactSupport_second hc).fderiv_apply ℝ (0, 1))

theorem integral_divergence_eq_zero (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    (∫ p, divergence h p) = 0 :=
  CompactMomentum.divergence_integral_zero (fun p => (h p).1) (fun p => (h p).2)
    (contDiff_infty.mp hh.fst 1) (contDiff_infty.mp hh.snd 1)
    (compactSupport_first hc) (compactSupport_second hc)

theorem divergence_periodized (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (p : Plane) :
    divergence (periodizeVector 1 h) p = periodize 1 (divergence h) p := by
  obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
  exact VortexTransport.divergence_periodizeVector zero_lt_one hh
    (fun q hq => hB q (subset_tsupport h hq)) p

/-- The actual scalar correction, built from the already manufactured
periodic logarithmic potential and the true divergence of the source. -/
def projectionPotential (h : Plane → Plane) (p : Plane) : ℝ :=
  -(2 * Real.pi)⁻¹ * convolve PeriodicLogarithmicPotential.potential (divergence h) p

theorem projectionPotential_contDiff (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (projectionPotential h) :=
  contDiff_const.mul (potential_convolution_contDiff (divergence h)
    (divergence_contDiff hh) (divergence_hasCompactSupport hc))

theorem projectionPotential_periodic (h : Plane → Plane) (p : Plane) (n : Lattice) :
    projectionPotential h (p + shift 1 n) = projectionPotential h p := by
  unfold projectionPotential
  rw [potential_convolution_periodic]

theorem coordinateLaplacian_const_mul (c : ℝ) {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Plane) :
    coordinateLaplacian (fun q => c * f q) p = c * coordinateLaplacian f p := by
  change coordinateLaplacian (fun q => c • f q) p = _
  simp only [coordinateLaplacian,
    iteratedFDeriv_const_smul_apply' (contDiff_infty.mp hf 2).contDiffAt,
    smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The correction solves the actual pointwise Poisson equation, with
its sign and normalization obtained from the proved Green identity. -/
theorem projectionPotential_laplacian (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (p : Plane) :
    coordinateLaplacian (projectionPotential h) p = -periodize 1 (divergence h) p := by
  unfold projectionPotential
  rw [coordinateLaplacian_const_mul _ (potential_convolution_contDiff (divergence h)
      (divergence_contDiff hh) (divergence_hasCompactSupport hc)),
    potential_convolution_laplacian (divergence h)
      (divergence_contDiff hh) (divergence_hasCompactSupport hc),
    integral_divergence_eq_zero h hh hc, sub_zero]
  field_simp [Real.pi_ne_zero]

theorem divergence_gradient_eq_coordinateLaplacian (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Plane) :
    divergence (planarGradient f) p = coordinateLaplacian f p := by
  rw [coordinateLaplacian_eq_directional f p (contDiff_infty.mp hf 2).contDiffAt]
  rfl

def projectedField (h : Plane → Plane) (p : Plane) : Plane :=
  periodizeVector 1 h p + planarGradient (projectionPotential h) p

theorem projectedField_contDiff (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (projectedField h) :=
  (periodizeVector_contDiff_of_compact zero_lt_one hc hh).add
    (planarGradient_contDiff (projectionPotential_contDiff h hh hc))

theorem projectedField_periodic (h : Plane → Plane) (p : Plane) (n : Lattice) :
    projectedField h (p + shift 1 n) = projectedField h p :=
  congrArg₂ (· + ·) (periodizeVector_shift 1 h p n)
    (planarGradient_periodic (projectionPotential_periodic h) p n)

/-- Solenoidality is a conclusion of the constructed Poisson correction. -/
theorem projectedField_divergence (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (p : Plane) :
    divergence (projectedField h) p = 0 := by
  have hH := periodizeVector_contDiff_of_compact zero_lt_one hc hh
  have hG := planarGradient_contDiff (projectionPotential_contDiff h hh hc)
  have hsum : divergence (projectedField h) p = divergence (periodizeVector 1 h) p +
      divergence (planarGradient (projectionPotential h)) p := by
    simp only [projectedField, divergence, Prod.fst_add, Prod.snd_add,
      directional_add (hH.differentiable (by simp) p).fst
        (hG.differentiable (by simp) p).fst,
      directional_add (hH.differentiable (by simp) p).snd
        (hG.differentiable (by simp) p).snd]
    ring
  rw [hsum, divergence_periodized h hh hc,
    divergence_gradient_eq_coordinateLaplacian _ (projectionPotential_contDiff h hh hc),
    projectionPotential_laplacian h hh hc, add_neg_cancel]

/-- The manufactured Green-field representation is the actual full Leray
projection in every natural Sobolev order.  The displayed decomposition
is definitional, while its smoothness, periodicity and divergence were
proved above. -/
theorem projection_planarSobolev (m : ℕ) (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    projection (m : ℝ) (planarSobolev m (periodizeVector 1 h)
      (periodizeVector_contDiff_of_compact zero_lt_one hc hh) (periodizeVector_shift 1 h)) =
      planarSobolev m (projectedField h) (projectedField_contDiff h hh hc)
        (projectedField_periodic h) :=
  projection_eq_of_gradient_decomposition m (projectedField h) (periodizeVector 1 h)
    (projectionPotential h) (projectedField_contDiff h hh hc)
    (periodizeVector_contDiff_of_compact zero_lt_one hc hh) (projectionPotential_contDiff h hh hc)
    (projectedField_periodic h) (periodizeVector_shift 1 h) (projectionPotential_periodic h)
    (projectedField_divergence h hh hc) rfl

/-- The full projection preserves the genuine input mean.  In particular,
zero planar component integrals give zero quotient mean of this actual
projected representative, without deleting the constant Fourier mode. -/
theorem projectedField_mean_zero_of_integrals_zero (m : ℕ) (h : Plane → Plane)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h)
    (h₁ : (∫ p, (h p).1) = 0) (h₂ : (∫ p, (h p).2) = 0) :
    mean (planarSobolev m (projectedField h) (projectedField_contDiff h hh hc)
      (projectedField_periodic h)).1 = 0 := by
  rw [← projection_planarSobolev m h hh hc, projection_mean]
  exact planarSobolev_mean_zero_of_periodize m (periodizeVector 1 h) h
    (periodizeVector_contDiff_of_compact zero_lt_one hc hh) (periodizeVector_shift 1 h)
    hh hc rfl h₁ h₂

end FlowAnalysis.GreenLerayProjection
