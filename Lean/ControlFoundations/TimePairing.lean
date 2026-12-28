module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalDifferenceEnergy
public import FlowAnalysis.SmoothForcedStability

/-!
# High order stability for different physical controls

The comparison uses a bound on the reference solution alone. The
perturbation in the controls enters as a squared Sobolev norm of the
difference of the original forces, before projection.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TimePairing

open FlowAnalysis PhysicalControlReachability PhysicalDifferenceEnergy
open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic
open ViscousProfiles HigherEnergyEvolution HigherEnergyForcing
open BoundedDerivative FourierSobolevEnergy SobolevLens PeriodicSobolev
open SmoothSobolev CoreTransportSobolev MixedLinearity
open DerivativeEnergyNorm
open scoped Topology

abbrev Plane := ℝ × ℝ


private theorem forcing_bound (m : ℕ) (x : Sobolev (m : ℝ)) {z : ℝ} (hz : 0 ≤ z) :
    2*z*forcingCoefficient m ‖projection (m : ℝ) x‖ ≤
      z^2 + (forcingCoefficient m 1)^2 * ‖x‖^2 := by
  have hn : ‖projection (m : ℝ) x‖ ≤ ‖x‖ := projection_norm_le _ x
  have hb := mul_le_mul_of_nonneg_left hn (forcingCoefficient_nonneg m zero_le_one)
  have he : forcingCoefficient m ‖projection (m : ℝ) x‖ ≤
      forcingCoefficient m 1 * ‖x‖ := by
    simpa only [forcingCoefficient,mul_one] using hb
  nlinarith [mul_le_mul_of_nonneg_left he hz, sq_nonneg (z-forcingCoefficient m 1 * ‖x‖)]

theorem derivative_bound (m : ℕ) (hm : 4 ≤ m) {ν : ℝ} (hν : 0 ≤ ν)
    (u v f g : ℝ → SmoothField) {t M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : HasDerivAt (fun q => realize m (u q)) (rhs m ν (u t) (f t)) t)
    (hve : HasDerivAt (fun q => realize m (v q)) (rhs m ν (v t) (g t)) t)
    (hbg : ‖realize (m+3) (v t)‖ ≤ M) (hdiff : ‖realize m (u t - v t)‖ ≤ 1) :
    ∃ r : ℝ, HasDerivAt (fun q => energyNorm m (realize m (u q - v q)) ^ 2) r t ∧
      r ≤ (2 * stabilityRate m M 1 + 1) * energyNorm m (realize m (u t - v t)) ^ 2 +
        (forcingCoefficient m 1)^2 * ‖realize m (f t - g t)‖^2 := by
  let d := rhs m ν (u t) (f t) - rhs m ν (v t) (g t)
  have hd : HasDerivAt (fun s => realize m (u s - v s)) d t := by
    simpa only [map_sub, Pi.sub_def] using hue.sub hve
  have hs : ∀ p, divergence (u t - v t : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have h := energyEnvelope_hasDerivAt m (fun s => ((u s - v s : SmoothField) : Plane → Plane))
    (fun s => smooth _) (fun s => periodic _)
    (fun a => multiDerivative m a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
      (fun s => ((u s - v s : SmoothField) : Plane → Plane)) (fun s => smooth _)
      (fun s => periodic _) hd)
  refine ⟨2 * energyScale m * ∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a d) (derivativeField m
      (ofPeriodicPlanar (u t - v t : SmoothField) (smooth _) (periodic _)) a)).re,?_,?_⟩
  · simpa only [energyNorm_realize_sq] using h
  have hp := forced_high_pairing_bound m hm (v t) (u t - v t : SmoothField)
    (smooth _) (smooth _) (periodic _) (periodic _) hv hs d
    (projection (m : ℝ) (realize m (f t - g t))) (δ := 1) (by norm_num) hν
    (by simpa only [one_smul, mixed, viscosity, convection] using
      SmoothForcedStability.difference_equation m ν (u t) (v t) (f t) (g t))
  have hN : (0:ℝ) ≤ 1 := zero_le_one
  have hA := backgroundCoefficient_nonneg m hM
  have hC := cubicCoefficient_nonneg m
  have hAm : backgroundCoefficient m ‖realize (m + 3) (v t)‖ ≤
      backgroundCoefficient m M := by
    unfold backgroundCoefficient
    exact mul_le_mul_of_nonneg_left hbg
      (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
        (FixedBackgroundEnergy.backgroundEnergyConstant_nonneg m))
  have hcontrol := energyEnvelope_controls_norm m (u t - v t : SmoothField) (smooth _) (periodic _)
  rw [← energyNorm_realize_sq] at hcontrol
  change ‖realize m (u t - v t)‖ ^ 2 ≤
    energyNorm m (realize m (u t - v t)) ^ 2 at hcontrol
  have hcubic : ‖realize m (u t - v t)‖ ^ 3 ≤
      1 * ‖realize m (u t - v t)‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hdiff
      (sq_nonneg ‖realize m (u t - v t)‖)]
  change _ ≤ 2 * backgroundCoefficient m ‖realize (m + 3) (v t)‖ *
      ‖realize m (u t - v t)‖ ^ 2 +
      2 * 1 * cubicCoefficient m * ‖realize m (u t - v t)‖ ^ 3 +
      2 * ‖realize m (u t - v t)‖ * forcingCoefficient m ‖projection (m : ℝ) (realize m (f t - g t))‖ at hp
  have hf := forcing_bound m (realize m (f t - g t)) (norm_nonneg (realize m (u t - v t)))
  have ha := mul_le_mul_of_nonneg_right hAm (sq_nonneg ‖realize m (u t - v t)‖)
  have hb := mul_le_mul_of_nonneg_left hcubic hC
  have he := mul_le_mul_of_nonneg_left hcontrol
    (add_nonneg hA (mul_nonneg hC hN))
  unfold stabilityRate
  nlinarith

end ControlFoundations.TimePairing
