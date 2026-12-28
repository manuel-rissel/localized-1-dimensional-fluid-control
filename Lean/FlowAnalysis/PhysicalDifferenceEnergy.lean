module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DerivativeEnergyNorm
public import FlowAnalysis.SmoothFreeEvolution
public import FlowAnalysis.ShiftedRemainderFromFree

@[expose] public section

/-!
# Energy evolution for the actual difference of two free physical curves

The difference and its genuine derivative are formed from the same supplied
physical free evolution. Subtracting the actual equations yields the true
mixed/self-convection equation. The existing physical commutator estimates
then control its derivative energy. Gronwall acts on that energy itself, so
the resulting norm stability has multiplicative prefactor one.

This file first exposes bounds on the two physical curves. The following
free-stability module derives those bounds from fixed initial data.
-/

noncomputable section

namespace FlowAnalysis.PhysicalDifferenceEnergy

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic
open ViscousProfiles HigherEnergyEvolution HigherEnergyForcing
open BoundedDerivative FourierSobolevEnergy SobolevLens PeriodicSobolev
open SmoothSobolev CoreTransportSobolev MixedLinearity
open DerivativeEnergyNorm
open scoped Topology

abbrev Plane := ℝ × ℝ

def viscosity (m : ℕ) (v : SmoothField) : Sobolev (m : ℝ) :=
  viscousSobolev m v (smooth v) (periodic v)

def convection (m : ℕ) (v : SmoothField) : Sobolev (m : ℝ) :=
  selfConvection m v (smooth v) (periodic v)

def mixed (m : ℕ) (u v : SmoothField) : Sobolev (m : ℝ) :=
  projectedMixed m u v (smooth u) (smooth v) (periodic u) (periodic v)

theorem viscosity_add (m : ℕ) (u v : SmoothField) :
    viscosity m (u + v) = viscosity m u + viscosity m v :=
  viscousSobolev_add m u v (smooth u) (smooth v) (periodic u) (periodic v)

theorem convection_add (m : ℕ) (u v : SmoothField) :
    convection m (u + v) = convection m u + mixed m u v + convection m v :=
  selfConvection_add m u v (smooth u) (smooth v) (periodic u) (periodic v)

theorem mixed_smul_left (m : ℕ) (c : ℝ) (u v : SmoothField) :
    mixed m (c • u) v = c • mixed m u v :=
  projectedMixed_smul_left m u v (smooth u) (smooth v) (periodic u) (periodic v) c

/-- Exact subtraction of the actual free physical right-hand sides. -/
theorem difference_equation (m : ℕ) (ν : ℝ) (u v : SmoothField) :
    (SmoothFreeEvolution.rhs m ν u - SmoothFreeEvolution.rhs m ν v) +
      mixed m v (u - v) + ν • viscosity m (u - v) + convection m (u - v) = 0 := by
  have he : v + (u - v) = u := by abel
  have hA := viscosity_add m v (u - v)
  have hB := convection_add m v (u - v)
  rw [he] at hA hB
  change (-ν • viscosity m u - convection m u -
    (-ν • viscosity m v - convection m v)) + _ + _ + _ = 0
  rw [hA, hB, smul_add]
  module

variable {ν : ℝ} (D : SmoothFreeEvolution.Data ν)

def difference (u v : SmoothField) (t : ℝ) : SmoothField := D.curve u t - D.curve v t

def differenceDerivative (m : ℕ) (u v : SmoothField) (t : ℝ) : Sobolev (m : ℝ) :=
  SmoothFreeEvolution.rhs m ν (D.curve u t) - SmoothFreeEvolution.rhs m ν (D.curve v t)

@[simp] theorem difference_initial (u v : SmoothField) : difference D u v 0 = u - v := by
  simp only [difference, D.initial]

theorem difference_divergence (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (t : ℝ) (p : Plane) :
    divergence (difference D u v t : Plane → Plane) p = 0 := by
  rw [difference, ShiftedRemainderFromFree.divergence_sub,
    D.divergence u hu, D.divergence v hv, sub_zero]

theorem difference_hasDerivAt (m : ℕ) (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => realize m (difference D u v s)) (differenceDerivative D m u v t) t := by
  simpa only [difference, differenceDerivative, map_sub, Pi.sub_def] using
    (D.hasDerivAt u hu m t ht).sub (D.hasDerivAt v hv m t ht)

theorem free_difference_equation (m : ℕ) (u v : SmoothField) (t : ℝ) :
    differenceDerivative D m u v t + mixed m (D.curve v t) (difference D u v t) +
      ν • viscosity m (difference D u v t) + convection m (difference D u v t) = 0 :=
  difference_equation m ν (D.curve u t) (D.curve v t)

/-- The genuine derivative of the actual squared energy norm. -/
theorem energy_hasDerivAt (m : ℕ) (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => energyNorm m (realize m (difference D u v s)) ^ 2)
      (2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (multiDerivative m a (differenceDerivative D m u v t))
          (derivativeField m (ofPeriodicPlanar (difference D u v t)
            (smooth _) (periodic _)) a)).re) t := by
  have h := energyEnvelope_hasDerivAt m (fun s => (difference D u v s : Plane → Plane))
    (fun s => smooth _) (fun s => periodic _)
    (fun a => multiDerivative m a (differenceDerivative D m u v t)) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
      (fun s => (difference D u v s : Plane → Plane)) (fun s => smooth _) (fun s => periodic _)
      (difference_hasDerivAt D m u v hu hv ht))
  simpa only [energyNorm_realize_sq] using h

def stabilityRate (m : ℕ) (M N : ℝ) : ℝ :=
  backgroundCoefficient m M + cubicCoefficient m * N

theorem stabilityRate_nonneg (m : ℕ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ stabilityRate m M N :=
  add_nonneg (backgroundCoefficient_nonneg m hM) (mul_nonneg (cubicCoefficient_nonneg m) hN)

/-- Physical commutator and viscosity estimates yield the actual difference
energy inequality. Bounds on the curves are explicit hypotheses. -/
theorem energy_derivative_bound (m : ℕ) (hm : 4 ≤ m) (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {M N t : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbackground : ‖realize (m + 3) (D.curve v t)‖ ≤ M)
    (hdifference : ‖realize m (difference D u v t)‖ ≤ N) :
    2 * energyScale m * ∑ a : MultiIndex m,
      (inner ℂ (multiDerivative m a (differenceDerivative D m u v t))
        (derivativeField m (ofPeriodicPlanar (difference D u v t)
          (smooth _) (periodic _)) a)).re ≤
      (2 * stabilityRate m M N) * energyNorm m (realize m (difference D u v t)) ^ 2 := by
  have hp := forced_high_pairing_bound m hm (D.curve v t) (difference D u v t)
    (smooth _) (smooth _) (periodic _) (periodic _) (D.divergence v hv t)
    (difference_divergence D u v hu hv t) (differenceDerivative D m u v t) 0
    (δ := 1) (by norm_num) hν
    (by simpa only [one_smul, mixed, viscosity, convection] using
      free_difference_equation D m u v t)
  have hA := backgroundCoefficient_nonneg m hM
  have hC := cubicCoefficient_nonneg m
  have hAm : backgroundCoefficient m ‖realize (m + 3) (D.curve v t)‖ ≤
      backgroundCoefficient m M := by
    unfold backgroundCoefficient
    exact mul_le_mul_of_nonneg_left hbackground
      (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
        (FixedBackgroundEnergy.backgroundEnergyConstant_nonneg m))
  have hcontrol := energyEnvelope_controls_norm m (difference D u v t) (smooth _) (periodic _)
  rw [← energyNorm_realize_sq] at hcontrol
  change ‖realize m (difference D u v t)‖ ^ 2 ≤
    energyNorm m (realize m (difference D u v t)) ^ 2 at hcontrol
  have hcubic : ‖realize m (difference D u v t)‖ ^ 3 ≤
      N * ‖realize m (difference D u v t)‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hdifference
      (sq_nonneg ‖realize m (difference D u v t)‖)]
  change _ ≤ 2 * backgroundCoefficient m ‖realize (m + 3) (D.curve v t)‖ *
      ‖realize m (difference D u v t)‖ ^ 2 +
      2 * 1 * cubicCoefficient m * ‖realize m (difference D u v t)‖ ^ 3 +
      2 * ‖realize m (difference D u v t)‖ * forcingCoefficient m ‖(0 : Sobolev (m : ℝ))‖ at hp
  simp only [norm_zero, forcingCoefficient, mul_zero, add_zero, mul_one] at hp
  have ha := mul_le_mul_of_nonneg_right hAm (sq_nonneg ‖realize m (difference D u v t)‖)
  have hb := mul_le_mul_of_nonneg_left hcubic hC
  have he := mul_le_mul_of_nonneg_left hcontrol
    (add_nonneg hA (mul_nonneg hC hN))
  unfold stabilityRate
  nlinarith

/-- Gronwall is applied to the exact squared energy norm. The multiplicative
constant is exactly one, so the estimate can be iterated over arbitrarily
fine meshes without accumulating norm-equivalence constants. -/
theorem energy_stability_of_bounds (m : ℕ) (hm : 4 ≤ m) (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {M N T : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbackground : ∀ t ∈ Icc (0 : ℝ) T, ‖realize (m + 3) (D.curve v t)‖ ≤ M)
    (hdifference : ∀ t ∈ Icc (0 : ℝ) T, ‖realize m (difference D u v t)‖ ≤ N) :
    ∀ t ∈ Icc (0 : ℝ) T,
      energyNorm m (realize m (difference D u v t)) ≤
        Real.exp (stabilityRate m M N * t) * energyNorm m (realize m (u - v)) := by
  let E : ℝ → ℝ := fun t => energyNorm m (realize m (difference D u v t)) ^ 2
  let d : ℝ → ℝ := fun t => 2 * energyScale m * ∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a (differenceDerivative D m u v t))
      (derivativeField m (ofPeriodicPlanar (difference D u v t) (smooth _) (periodic _)) a)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt E (d t) t :=
    fun t ht => energy_hasDerivAt D m u v hu hv ht.1
  have hc : ContinuousOn E (Icc (0 : ℝ) T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) T,
      d t ≤ (2 * stabilityRate m M N) * E t + 0 := by
    intro t ht
    simpa only [add_zero] using energy_derivative_bound D m hm u v hu hv hν hM hN
      (hbackground t ⟨ht.1, ht.2.le⟩) (hdifference t ⟨ht.1, ht.2.le⟩)
  have hg := le_gronwallBound_of_liminf_deriv_right_le hc
    (fun t ht r hr => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl (E 0)) hb
  intro t ht
  have hh := hg t ht
  simp only [gronwallBound_ε0, sub_zero, E, difference_initial] at hh
  have hexp : Real.exp ((2 * stabilityRate m M N) * t) =
      Real.exp (stabilityRate m M N * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hh
  apply (sq_le_sq₀ (energyNorm_nonneg m _)
    (mul_nonneg (Real.exp_pos _).le (energyNorm_nonneg m _))).mp
  simpa only [mul_pow, mul_comm] using hh

end FlowAnalysis.PhysicalDifferenceEnergy
