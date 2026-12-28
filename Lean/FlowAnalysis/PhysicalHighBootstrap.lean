module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.H2NonlinearEnergy
public import FlowAnalysis.SharpNonlinearEnergy
public import FlowAnalysis.DissipationSobolevBridge
public import FlowAnalysis.HigherEnergySobolevBridge
public import FlowAnalysis.DerivativeEnergyNorm
public import FlowAnalysis.PhysicalControlReachability

@[expose] public section

/-!
# Retaining viscous dissipation in the physical high-order inequalities

The actual projected Navier--Stokes right-hand side gives an exact derivative
energy balance. The H2 commutator is absorbed into viscosity using genuine
H3 coercivity. At higher orders the cubic bound has a coefficient controlled
by the preceding level's square-integrable Sobolev norm. These estimates
retain the dissipation needed to advance to the next order.
-/

noncomputable section

namespace FlowAnalysis.PhysicalHighBootstrap

open Set RealSmoothSobolev TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open CoreTransportSobolev Periodization PhysicalStress PhysicalQuadratic ViscousProfiles
open FourierSobolevEnergy PeriodicSobolev StokesDerivativeEnergy PhysicalHighEnergy
open BoundedDerivative HigherEnergySobolevBridge HigherEnergyEvolution SobolevDerivativeBounds
open PhysicalEnergyEvolution DerivativeEnergyCancellation DissipationSobolevBridge

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

def energy (m : ℕ) (u : SmoothField) : ℝ :=
  derivativeEnergy m (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)))

def dissipation (m : ℕ) (u : SmoothField) : ℝ :=
  derivativeDissipation m (ofPeriodicPlanar u (smooth u) (periodic u))

def nonlinearPairing (m : ℕ) (u : SmoothField) : ℝ :=
  transportDerivativePairing m u u (smooth u) (smooth u) (periodic u) (periodic u)

def forcePairing (m : ℕ) (u f : SmoothField) : ℝ :=
  derivativePairing m (ofPeriodicPlanar f (smooth f) (periodic f))
    (ofPeriodicPlanar u (smooth u) (periodic u))

def energyRate (m : ℕ) (ν : ℝ) (u f : SmoothField) : ℝ :=
  2 * ∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a (PhysicalControlReachability.rhs m ν u f))
      (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re

theorem energy_nonneg (m : ℕ) (u : SmoothField) : 0 ≤ energy m u :=
  derivativeEnergy_nonneg m _

theorem dissipation_nonneg (m : ℕ) (u : SmoothField) : 0 ≤ dissipation m u :=
  derivativeDissipation_nonneg m _

theorem norm_sq_le_energy (m : ℕ) (u : SmoothField) :
    ‖realize m u‖ ^ 2 ≤ energyScale m * energy m u :=
  energyEnvelope_controls_norm m u (smooth u) (periodic u)

theorem next_norm_sq_le (m : ℕ) (u : SmoothField) :
    ‖realize (m + 1) u‖ ^ 2 ≤ coercivityConstant m * (energy m u + dissipation m u) :=
  DissipationSobolevBridge.next_norm_sq_le m _

theorem rhs_word_pairing (m : ℕ) (ν : ℝ) (u f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) (a : MultiIndex m) :
    (inner ℂ (multiDerivative m a (PhysicalControlReachability.rhs m ν u f))
      (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re =
    (inner ℂ (derivativeField m (ofPeriodicPlanar f (smooth f) (periodic f)) a)
      (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re -
    ν * (inner ℂ (differentiatedViscous m u (smooth u) (periodic u) a)
      (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re -
    (inner ℂ (differentiatedSelf m u (smooth u) (periodic u) a)
      (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re := by
  have he : multiDerivative m a (PhysicalControlReachability.rhs m ν u f) =
      leray (derivativeField m (ofPeriodicPlanar f (smooth f) (periodic f)) a) -
        ν • differentiatedViscous m u (smooth u) (periodic u) a -
        differentiatedSelf m u (smooth u) (periodic u) a := by
    change (multiDerivative m a).restrictScalars ℝ
      (projection (m : ℝ) (realize m f) -
        ν • viscousSobolev m u (smooth u) (periodic u) -
        selfConvection m u (smooth u) (periodic u)) = _
    simp only [map_sub, map_smul, ContinuousLinearMap.coe_restrictScalars']
    rw [multiDerivative_projection, realize_apply, multiDerivative_planarSobolev,
      multiDerivative_viscousSobolev, multiDerivative_selfConvection]
  rw [he, inner_sub_left, inner_sub_left, Complex.sub_re, Complex.sub_re,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul]
  congr 2
  exact congrArg Complex.re (projected_word_pairing _ _
    (TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence u (smooth u) (periodic u) hu)
    (coordinateIndices m a))

/-- Exact energy balance of the actual physical right-hand side, before
estimating or discarding any term. -/
theorem energyRate_eq (m : ℕ) (ν : ℝ) (u f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) :
    energyRate m ν u f = -2 * ν * dissipation m u -
      2 * nonlinearPairing m u + 2 * forcePairing m u f := by
  unfold energyRate
  simp_rw [rhs_word_pairing m ν u f hu]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hD : (∑ a : MultiIndex m,
      (inner ℂ (differentiatedViscous m u (smooth u) (periodic u) a)
        (derivativeField m (ofPeriodicPlanar u (smooth u) (periodic u)) a)).re) =
      dissipation m u := by
    unfold differentiatedViscous
    rw [ofPeriodicPlanar_negativeLaplacian]
    exact derivativeViscousPairing_eq_dissipation m _
  rw [hD]
  change 2 * (forcePairing m u f - ν * dissipation m u - nonlinearPairing m u) = _
  ring

theorem forcePairing_bound (m : ℕ) (u f : SmoothField) :
    |forcePairing m u f| ≤ derivativeEnergyConstant m * ‖realize m f‖ * ‖realize m u‖ :=
  derivativePairing_bound m _ _

theorem forcing_young (m : ℕ) (u f : SmoothField) :
    2 * |forcePairing m u f| ≤
      (derivativeEnergyConstant m) ^ 2 * ‖realize m f‖ ^ 2 + energyScale m * energy m u := by
  have h := forcePairing_bound m u f
  have hE := norm_sq_le_energy m u
  nlinarith [sq_nonneg (derivativeEnergyConstant m * ‖realize m f‖ - ‖realize m u‖)]

private theorem weighted_young {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (C x y : ℝ) :
    2 * C * x * y ≤ (ν / K) * y ^ 2 + (K * C ^ 2 / ν) * x ^ 2 := by
  apply (mul_le_mul_iff_right₀ (mul_pos hν hK)).mp
  have he : (ν * K) * ((ν / K) * y ^ 2 + (K * C ^ 2 / ν) * x ^ 2) =
      ν ^ 2 * y ^ 2 + K ^ 2 * C ^ 2 * x ^ 2 := by
    field_simp [hν.ne', hK.ne']
  rw [he]
  nlinarith [sq_nonneg (ν * y - K * C * x)]

def h2Coefficient (ν : ℝ) : ℝ :=
  coercivityConstant 2 * H2NonlinearEnergy.energyConstant ^ 2 / ν * energyScale 2

theorem h2Coefficient_nonneg {ν : ℝ} (hν : 0 < ν) : 0 ≤ h2Coefficient ν := by
  unfold h2Coefficient
  have hK := (coercivityConstant_pos 2).le
  have hs := energyScale_nonneg 2
  positivity

/-- Actual H2 nonlinear energy can be absorbed into one half of the viscous
energy, leaving a coefficient proportional to the actual H2 squared norm. -/
theorem h2_nonlinear_absorption {ν : ℝ} (hν : 0 < ν) (u : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) :
    2 * |nonlinearPairing 2 u| ≤ ν * dissipation 2 u +
      (ν + h2Coefficient ν * ‖realize 2 u‖ ^ 2) * energy 2 u := by
  have hb := H2NonlinearEnergy.selfConvectionDerivativePairing_bound u (smooth u) (periodic u) hu
  change _ ≤ H2NonlinearEnergy.energyConstant * ‖realize 2 u‖ ^ 2 * ‖realize 3 u‖ at hb
  have hy := next_norm_sq_le 2 u
  have hx := norm_sq_le_energy 2 u
  have he := energy_nonneg 2 u
  have hd := dissipation_nonneg 2 u
  have hK := coercivityConstant_pos 2
  have hC : 0 ≤ coercivityConstant 2 * H2NonlinearEnergy.energyConstant ^ 2 / ν :=
    div_nonneg (mul_nonneg hK.le (sq_nonneg _)) hν.le
  have hxx : (‖realize 2 u‖ ^ 2) ^ 2 ≤
      energyScale 2 * ‖realize 2 u‖ ^ 2 * energy 2 u := by
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg ‖realize 2 u‖)]
  calc
    _ ≤ 2 * H2NonlinearEnergy.energyConstant * (‖realize 2 u‖ ^ 2) * ‖realize 3 u‖ := by
      change 2 * |transportDerivativePairing 2 u u (smooth u) (smooth u) (periodic u) (periodic u)| ≤ _
      nlinarith [hb]
    _ ≤ (ν / coercivityConstant 2) * ‖realize 3 u‖ ^ 2 +
        (coercivityConstant 2 * H2NonlinearEnergy.energyConstant ^ 2 / ν) *
          (‖realize 2 u‖ ^ 2) ^ 2 := weighted_young hν hK _ _ _
    _ ≤ (ν / coercivityConstant 2) *
          (coercivityConstant 2 * (energy 2 u + dissipation 2 u)) +
        (coercivityConstant 2 * H2NonlinearEnergy.energyConstant ^ 2 / ν) *
          (energyScale 2 * ‖realize 2 u‖ ^ 2 * energy 2 u) :=
      add_le_add (mul_le_mul_of_nonneg_left hy (div_nonneg hν.le hK.le))
        (mul_le_mul_of_nonneg_left hxx hC)
    _ = _ := by
      unfold h2Coefficient
      field_simp [hK.ne', hν.ne']
      ring

/-- The endpoint H2 differential inequality retains enough genuine viscosity
to control the H3 square integral at the following bootstrap step. -/
theorem h2_energyRate_bound {ν : ℝ} (hν : 0 < ν) (u f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) :
    energyRate 2 ν u f + ν * dissipation 2 u ≤
      (ν + energyScale 2 + h2Coefficient ν * ‖realize 2 u‖ ^ 2) * energy 2 u +
        (derivativeEnergyConstant 2) ^ 2 * ‖realize 2 f‖ ^ 2 := by
  rw [energyRate_eq 2 ν u f hu]
  have hB := h2_nonlinear_absorption hν u hu
  have hF := forcing_young 2 u f
  nlinarith [le_abs_self (nonlinearPairing 2 u), neg_le_abs (nonlinearPairing 2 u),
    le_abs_self (forcePairing 2 u f)]

def highCoefficient (m : ℕ) : ℝ :=
  2 * SharpNonlinearEnergy.highEnergyConstant m * energyScale m

theorem highCoefficient_nonneg (m : ℕ) : 0 ≤ highCoefficient m := by
  unfold highCoefficient
  exact mul_nonneg (mul_nonneg (by norm_num)
    (SharpNonlinearEnergy.highEnergyConstant_nonneg m)) (energyScale_nonneg m)

/-- Above H2 the cubic term has an integrable coefficient whenever the previous
level has supplied the Hm square integral. -/
theorem high_nonlinear_bound (m : ℕ) (hm : 3 ≤ m) (u : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0) :
    2 * |nonlinearPairing m u| ≤
      highCoefficient m * (1 + ‖realize m u‖ ^ 2) * energy m u := by
  have hB := SharpNonlinearEnergy.selfConvectionDerivativePairing_bound
    m hm u (smooth u) (periodic u) hu
  change _ ≤ SharpNonlinearEnergy.highEnergyConstant m * ‖realize m u‖ ^ 3 at hB
  have hx := norm_sq_le_energy m u
  have hn := norm_nonneg (realize m u)
  have hC := SharpNonlinearEnergy.highEnergyConstant_nonneg m
  have hsmall : ‖realize m u‖ ≤ 1 + ‖realize m u‖ ^ 2 := by nlinarith [sq_nonneg (‖realize m u‖ - 1)]
  have h1 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖realize m u‖)
  have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 + ‖realize m u‖ ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 2 * SharpNonlinearEnergy.highEnergyConstant m by positivity)
  unfold highCoefficient
  change 2 * |transportDerivativePairing m u u (smooth u) (smooth u) (periodic u) (periodic u)| ≤ _
  nlinarith [hB]

theorem high_energyRate_bound (m : ℕ) (hm : 3 ≤ m) {ν : ℝ} (hν : 0 ≤ ν)
    (u f : SmoothField) (hu : ∀ p, divergence (u : Plane → Plane) p = 0) :
    energyRate m ν u f + ν * dissipation m u ≤
      (highCoefficient m * (1 + ‖realize m u‖ ^ 2) + energyScale m) * energy m u +
        (derivativeEnergyConstant m) ^ 2 * ‖realize m f‖ ^ 2 := by
  rw [energyRate_eq m ν u f hu]
  have hB := high_nonlinear_bound m hm u hu
  have hF := forcing_young m u f
  have hD := mul_nonneg hν (dissipation_nonneg m u)
  nlinarith [neg_le_abs (nonlinearPairing m u), le_abs_self (forcePairing m u f)]

/-- An actual strong Sobolev evolution gives the genuine derivative energy
identity; the scalar inequality is not supplied as a hypothesis. -/
theorem energy_hasDerivAt (m : ℕ) (ν : ℝ) (u : ℝ → SmoothField) (f : SmoothField) (t : ℝ)
    (htime : HasDerivAt (fun s => realize m (u s))
      (PhysicalControlReachability.rhs m ν (u t) f) t) :
    HasDerivAt (fun s => energy m (u s)) (energyRate m ν (u t) f) t := by
  apply derivativeEnergy_hasDerivAt m
    (fun s => ofPeriodicPlanar (u s) (smooth _) (periodic _))
    (fun a => multiDerivative m a (PhysicalControlReachability.rhs m ν (u t) f)) t
  intro a
  exact hasDerivAt_derivativeField_of_planarSobolev m a
    (fun s => (u s : Plane → Plane)) (fun s => smooth _) (fun s => periodic _) htime

end FlowAnalysis.PhysicalHighBootstrap
