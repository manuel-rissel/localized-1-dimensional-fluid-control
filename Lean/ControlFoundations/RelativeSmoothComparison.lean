module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RelativeTests

/-!
# Relative energy of a smooth comparison state

At a fixed time, the comparison state need not be part of a trajectory.
The two right hand sides are first evaluated with the same force. This
lets us use the unit-cell Ladyzhenskaya estimate without any smoothness
or solenoidality assumption on the actual L² force.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set FlowAnalysis Registry PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open PhysicalControlReachability (rhs)
open PhysicalEnergyEvolution (real_inner_symm abs_real_inner_le_norm)
open ForcedEnergyEstimate (rate)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 850000

variable {ν T : ℝ}

private theorem scaled_pair (z : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)) (v : SmoothField) :
    pairing (realization 0 z) (physical v) =
      period ^ 2 * (inner ℂ z.val (realize 0 v).val).re := by
  have h := PeriodWeakTimeIntegral.testPair_rescale period_pos v z
  rw [WeakTest.test_eq, RoughWeakTimeIntegral.testPair_apply, real_inner_symm] at h
  exact h

private theorem dissipation_physical (u : SmoothField) :
    dissipation (physical u) = PhysicalLadyzhenskaya.gradientEnergy u := by
  let w := PeriodGeometry.rescale period_pos u
  change dissipation (PeriodL2.smooth period_pos w) = _
  rw [SobolevNorm.dissipation_smooth,
    ← (PeriodL2.pullback period_pos).norm_map
      (PeriodL2.smooth period_pos (PeriodEnergyBalance.coordinateField w 0)),
    ← (PeriodL2.pullback period_pos).norm_map
      (PeriodL2.smooth period_pos (PeriodEnergyBalance.coordinateField w 1)),
    PeriodEnergyBalance.coordinateL2_normalize, PeriodEnergyBalance.coordinateL2_normalize]
  dsimp only [w]
  rw [(PeriodGeometry.rescale period_pos).symm_apply_apply]
  rfl

open TorusSobolev TorusFourier PhysicalEnergy ViscousProfiles PhysicalQuadratic in
private theorem rhs_self (μ : ℝ) (u g : SmoothField) (hu : u ∈ solenoidalFields) :
    (inner ℂ (rhs 0 μ u g).val (realize 0 u).val).re =
      (inner ℂ (realize 0 g).val (realize 0 u).val).re -
        μ * PhysicalLadyzhenskaya.gradientEnergy u := by
  have hc : inner ℂ (selfConvection 0 u (smooth _) (periodic _)).val (realize 0 u).val = 0 :=
    selfConvection_inner_zero 0 u (smooth u) (periodic u) hu
  have hv : (inner ℂ (viscousSobolev 0 u (smooth _) (periodic _)).val (realize 0 u).val).re =
      PhysicalLadyzhenskaya.gradientEnergy u :=
    viscousSobolev_dissipation 0 u (smooth u) (periodic u)
  have hp : leray (realize 0 u).val = (realize 0 u).val :=
    TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero u (smooth u) (periodic u) hu
  change (inner ℂ ((projection ((0 : ℕ) : ℝ) (realize 0 g)).val -
    μ • (viscousSobolev 0 u (smooth _) (periodic _)).val -
    (selfConvection 0 u (smooth _) (periodic _)).val) (realize 0 u).val).re = _
  rw [inner_sub_left, inner_sub_left, hc, sub_zero, Complex.sub_re,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul, hv,
    projection_underlying, leray_self_adjoint, hp]

private theorem energy_self (ν : ℝ) (u g : SmoothField) (hu : u ∈ solenoidalFields) :
    pairing (realization 0 (rhs 0 (ν / period ^ 2) u g)) (physical u) =
      pairing (physical g) (physical u) - ν * dissipation (physical u) := by
  rw [scaled_pair, rhs_self _ _ _ hu, ← realization_realize 0 g, scaled_pair,
    dissipation_physical]
  have hp := period_pos.ne'
  field_simp

private theorem tested_physical (ν : ℝ) (u g w : PeriodGeometry.Field period)
    (hu : ∀ p, PhysicalStress.divergence u p = 0)
    (hw : ∀ p, PhysicalStress.divergence w p = 0) :
    testedRHS ν (PeriodL2.smooth period_pos u) (PeriodL2.smooth period_pos g)
        (PeriodGeometry.quotient period_pos w) =
      PeriodWeakTimeIntegral.testPair period_pos w
        (PeriodRoughTrajectories.rhs period_pos ((0 : ℕ) : ℝ) ν u g) := by
  have hq : toL2 (PeriodGeometry.quotient period_pos w) = PeriodL2.smooth period_pos w :=
    EnergyRegistry.toL2_quotient w
  rw [PeriodRoughTrajectories.rhs, map_sub, map_sub, map_smul, smul_eq_mul,
    WeakTest.test_project w hw, WeakTest.test_project w hw, WeakTest.test_eq,
    WeakTest.test_eq, WeakTest.test_eq, PeriodRealSobolev.realize_underlying,
    PeriodRealSobolev.realize_underlying, PeriodRealSobolev.realize_underlying]
  erw [testedRHS, hq, TestDiffusion.identity, TestTransport.identity _ _ hu]
  exact (sub_eq_add_neg _ _).symm

private theorem tested_unit (ν : ℝ) (u g w : SmoothField) (hu : u ∈ solenoidalFields)
    (hw : w ∈ solenoidalFields) :
    testedRHS ν (physical u) (physical g)
        (PeriodGeometry.quotient period_pos (PeriodGeometry.rescale period_pos w)) =
      pairing (realization 0 (rhs 0 (ν / period ^ 2) u g)) (physical w) := by
  have h := tested_physical ν (PeriodGeometry.rescale period_pos u)
    (PeriodGeometry.rescale period_pos g) (PeriodGeometry.rescale period_pos w)
    (fun p => (PeriodDifferential.divergence_rescale period_pos u p).trans (hu _))
    (fun p => (PeriodDifferential.divergence_rescale period_pos w p).trans (hw _))
  rw [PeriodRoughTrajectories.rhs_rescale, RealOrderPhysicalTrajectories.rhsReal_nat,
    WeakTest.test_eq] at h
  exact h

private theorem comparison_smooth (hν : 0 < ν) (u w g : SmoothField)
    (hu : u ∈ solenoidalFields) (hw : w ∈ solenoidalFields) :
    2 * pairing (realization 0 (rhs 0 (ν / period ^ 2) u g) -
        realization 0 (rhs 0 (ν / period ^ 2) w g)) (physical u - physical w) ≤
      (1 + 2 * (ν / period ^ 2) + rate (ν / period ^ 2) * ‖realize 1 w‖ ^ 2) *
        ‖physical u - physical w‖ ^ 2 := by
  have hμ := div_pos hν (sq_pos_of_pos period_pos)
  have h := ForcedEnergyEstimate.energy_derivative_bound hμ u w g g hu hw
  rw [sub_self, map_zero, show ((0 : TorusSobolev.Sobolev ((0 : ℕ) : ℝ))).val = 0 by rfl,
    norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have h' := le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 3))
      (sq_nonneg ‖realize 1 (u - w)‖))) h
  rw [← map_sub, ← physical_sub, scaled_pair, ← realization_realize 0 (u - w)]
  have hn : ‖realization 0 (realize 0 (u - w))‖ =
      period * ‖(realize 0 (u - w)).val‖ := by
    rw [realization_realize, physical_sub, EnergyApproximation.norm_physical, map_sub]
    rfl
  rw [hn, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg period)]

private theorem force_bound (f g u w : L2) :
    2 * (pairing f u - pairing g u - pairing f w + pairing g w) ≤
      ‖u - w‖ ^ 2 + ‖f - g‖ ^ 2 := by
  have he : pairing f u - pairing g u - pairing f w + pairing g w =
      pairing (f - g) (u - w) := by
    simp only [pairing, inner_sub_left, inner_sub_right, Complex.sub_re]
    ring
  rw [he]
  have h : pairing (f - g) (u - w) ≤ ‖f - g‖ * ‖u - w‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  nlinarith only [h, sq_nonneg (‖f - g‖ - ‖u - w‖)]

theorem relative_smooth (hν : 0 < ν) (v : Reference (ν / period ^ 2) T)
    {s : ℝ} (hs : s ∈ Icc 0 T) (u : SmoothField) (hu : u ∈ solenoidalFields) (f : L2) :
    2 * (pairing f (physical u) - ν * dissipation (physical u) +
      pairing (drive v s) (velocity v s) - ν * dissipation (velocity v s) -
      testedRHS ν (physical u) f (testV v s) - pairing (physical u) (deriv (velocity v) s)) ≤
    (2 + 2 * (ν / period ^ 2) + rate (ν / period ^ 2) * ‖realize 1 (v.state s)‖ ^ 2) *
      ‖physical u - velocity v s‖ ^ 2 + ‖f - drive v s‖ ^ 2 := by
  let w := v.state s
  let g := field v.force s
  have hw : w ∈ solenoidalFields := v.divergence s hs
  have h := comparison_smooth hν u w g hu hw
  have he (x y a b : L2) : pairing (x - y) (a - b) =
      pairing x a - pairing x b - pairing a y + pairing y b := by
    simp only [pairing, inner_sub_left, inner_sub_right, Complex.sub_re]
    rw [real_inner_symm a y]
    ring
  rw [he, energy_self ν u g hu, energy_self ν w g hw, ← tested_unit ν u g w hu hw] at h
  have ht : testedRHS ν (physical u) f (testV v s) =
      testedRHS ν (physical u) (physical g) (testV v s) + pairing f (physical w) -
        pairing (physical g) (physical w) := by
    simp only [testedRHS, toL2_testV, velocity, w]
    ring
  rw [ht, (velocity_hasDerivAt v s hs).deriv]
  unfold velocity drive testV
  dsimp only [g, w] at h ⊢
  linarith only [h, force_bound f (physical (field v.force s)) (physical u)
    (physical (v.state s))]

end ControlFoundations.EnergyComparison
