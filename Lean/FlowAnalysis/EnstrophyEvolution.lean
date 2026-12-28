module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.NonlinearEnstrophy
public import FlowAnalysis.BoundedDerivative
public import FlowAnalysis.PhysicalControlReachability

@[expose] public section

/-!
# Gradient energy of actual two-dimensional Navier--Stokes curves

Spatial derivative maps carry a genuine H1 time derivative to L2. The
Hilbert chain rule and integration by parts identify the derivative of
gradient energy with twice the Stokes pairing. Nonlinear cancellation then
gives the enstrophy balance and the viscosity-dependent forcing estimate.
-/

noncomputable section

namespace FlowAnalysis.EnstrophyEvolution

open Set MeasureTheory TorusFourier TorusSmooth TorusSobolev SmoothSobolev
open TorusLaplacian CoreTransportSobolev RealSmoothSobolev SobolevLens
open ViscousProfiles PhysicalEnergy PhysicalEnergyEvolution BoundedDerivative
open PhysicalQuadratic NonlinearEnstrophy FourierLeray TorusSolenoidal

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def smoothQuotient (u : SmoothField) : SmoothVector := ofPeriodicPlanar u (smooth u) (periodic u)

def velocity (u : SmoothField) : TorusL2 := vectorL2 (smoothQuotient u)

def stokes (u : SmoothField) : TorusL2 := vectorL2 (negativeLaplacianSmooth (smoothQuotient u))

def gradientEnergy (u : SmoothField) : ℝ :=
  ‖coordinateL2 (smoothQuotient u) 0‖ ^ 2 + ‖coordinateL2 (smoothQuotient u) 1‖ ^ 2

theorem gradientEnergy_nonneg (u : SmoothField) : 0 ≤ gradientEnergy u := by
  unfold gradientEnergy
  positivity

theorem stokes_eq_viscous (u : SmoothField) :
    stokes u = (viscousSobolev 0 u (smooth u) (periodic u)).val := by
  rw [viscousSobolev_eq_smooth]
  rfl

theorem velocity_eq_realize (u : SmoothField) : velocity u = (realize 0 u).val := rfl

theorem coordinate_hasDerivAt {u : ℝ → SmoothField} {v : SmoothField} {t : ℝ}
    (hu : HasDerivAt (fun s => realize 1 (u s)) (realize 1 v) t) (j : Fin 2) :
    HasDerivAt (fun s => coordinateL2 (smoothQuotient (u s)) j)
      (coordinateL2 (smoothQuotient v) j) t := by
  have h := hasDerivAt_wordDerivative 1 [j] (by simp) hu
  change HasDerivAt
    (fun s => wordDerivative 1 [j] _ (ofSmoothVector 1 (smoothQuotient (u s))))
    (wordDerivative 1 [j] _ (ofSmoothVector 1 (smoothQuotient v))) t at h
  simpa only [wordDerivative_ofSmoothVector, coordinateL2] using h

/-- The energy derivative is obtained from the actual spatial and temporal derivatives. -/
theorem gradientEnergy_hasDerivAt {u : ℝ → SmoothField} {v : SmoothField} {t : ℝ}
    (hu : HasDerivAt (fun s => realize 1 (u s)) (realize 1 v) t) :
    HasDerivAt (fun s => gradientEnergy (u s))
      (2 * (inner ℂ (velocity v) (stokes (u t))).re) t := by
  have h0 := norm_sq_hasDerivAt (coordinate_hasDerivAt hu 0)
  have h1 := norm_sq_hasDerivAt (coordinate_hasDerivAt hu 1)
  have hp : (inner ℂ (velocity v) (stokes (u t))).re =
      (inner ℂ (coordinateL2 (smoothQuotient v) 0) (coordinateL2 (smoothQuotient (u t)) 0)).re +
      (inner ℂ (coordinateL2 (smoothQuotient v) 1) (coordinateL2 (smoothQuotient (u t)) 1)).re := by
    rw [real_inner_symm (velocity v) (stokes (u t))]
    change (inner ℂ (vectorL2 (negativeLaplacianSmooth (smoothQuotient (u t))))
      (vectorL2 (smoothQuotient v))).re = _
    rw [negativeLaplacianSmooth_inner, Complex.add_re,
      real_inner_symm (coordinateL2 (smoothQuotient (u t)) 0) (coordinateL2 (smoothQuotient v) 0),
      real_inner_symm (coordinateL2 (smoothQuotient (u t)) 1) (coordinateL2 (smoothQuotient v) 1)]
  simpa only [gradientEnergy, hp, mul_add] using h0.fun_add h1

/-- Testing the actual projected equation with Au removes both Leray and convection. -/
theorem rhs_stokes_pairing (ν : ℝ) (u f : SmoothField)
    (hdiv : ∀ p, PhysicalStress.divergence (u : Plane → Plane) p = 0) :
    (inner ℂ (PhysicalControlReachability.rhs 0 ν u f).val (stokes u)).re =
      (inner ℂ (velocity f) (stokes u)).re - ν * ‖stokes u‖ ^ 2 := by
  have hA : (viscousSobolev 0 u (smooth u) (periodic u)).val = stokes u :=
    (stokes_eq_viscous u).symm
  have hB : inner ℂ (selfConvection 0 u (smooth u) (periodic u)).val (stokes u) = 0 := by
    rw [stokes_eq_viscous]
    exact selfConvection_stokes_inner_zero 0 u (smooth u) (periodic u) hdiv
  have hsol : leray (stokes u) = stokes u := by
    rw [stokes_eq_viscous]
    change leray (physicalL2 (negativeLaplacian u) _ _) = physicalL2 (negativeLaplacian u) _ _
    exact leray_ofPeriodicPlanar_of_divergence_zero (negativeLaplacian u)
      (negativeLaplacian_contDiff (smooth u)) (negativeLaplacian_periodic (periodic u))
      (negativeLaplacian_divergence u (smooth u) (periodic u) hdiv)
  change (inner ℂ (leray (velocity f) -
    ν • (viscousSobolev 0 u (smooth u) (periodic u)).val -
    (selfConvection 0 u (smooth u) (periodic u)).val) (stokes u)).re = _
  rw [hA, inner_sub_left, inner_sub_left, Complex.sub_re, Complex.sub_re,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul, complex_inner_self_re,
    hB, Complex.zero_re, sub_zero,
    leray_self_adjoint, hsol]

/-- The exact instantaneous gradient-energy balance for a physical NS derivative. -/
theorem ns_gradientEnergy_hasDerivAt {u : ℝ → SmoothField} {v f : SmoothField} {ν t : ℝ}
    (hu : HasDerivAt (fun s => realize 1 (u s)) (realize 1 v) t)
    (hdiv : ∀ p, PhysicalStress.divergence (u t : Plane → Plane) p = 0)
    (heq : (realize 0 v).val = (PhysicalControlReachability.rhs 0 ν (u t) f).val) :
    HasDerivAt (fun s => gradientEnergy (u s))
      (2 * (inner ℂ (velocity f) (stokes (u t))).re - 2 * ν * ‖stokes (u t)‖ ^ 2) t := by
  have h := gradientEnergy_hasDerivAt hu
  rw [velocity_eq_realize, heq, rhs_stokes_pairing ν (u t) f hdiv] at h
  convert h using 1
  ring

/-- Young's inequality with the actual viscosity, requiring no vorticity force regularity. -/
theorem forcing_stokes_bound {ν : ℝ} (hν : 0 < ν) (f a : TorusL2) :
    2 * (inner ℂ f a).re ≤ ν * ‖a‖ ^ 2 + ν⁻¹ * ‖f‖ ^ 2 := by
  apply (mul_le_mul_iff_right₀ hν).mp
  rw [mul_add, ← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne', one_mul]
  have hi := (le_abs_self (inner ℂ f a).re).trans (abs_real_inner_le_norm f a)
  have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * ν)
  nlinarith [sq_nonneg (ν * ‖a‖ - ‖f‖)]

theorem gradientEnergy_rate_bound {ν : ℝ} (hν : 0 < ν) (u f : SmoothField) :
    (2 * (inner ℂ (velocity f) (stokes u)).re - 2 * ν * ‖stokes u‖ ^ 2) +
      ν * ‖stokes u‖ ^ 2 ≤ ν⁻¹ * ‖velocity f‖ ^ 2 := by
  linarith [forcing_stokes_bound hν (velocity f) (stokes u)]

end FlowAnalysis.EnstrophyEvolution
