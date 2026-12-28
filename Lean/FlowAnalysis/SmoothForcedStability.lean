module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSwitchInhomogeneousGronwall
public import FlowAnalysis.SmoothEvolutionUniqueness

@[expose] public section

/-!
# Quantitative L2 stability with different actual forces

The physical difference equation contains the actual Leray projection of
the forcing difference. Its L2 contraction and the physical energy identities
give estimates for nonzero initial error and nonzero forcing error. These
apply directly to smooth Galerkin curves represented with their actual
unprojected residual forces.
-/

noncomputable section

namespace FlowAnalysis.SmoothForcedStability

open Set RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalDifferenceEnergy PhysicalControlReachability
open PhysicalEnergy PhysicalEnergyEvolution CoreTransportSobolev
open PhysicalQuadratic ViscousProfiles PhysicalSobolevLowering

abbrev Plane := ℝ × ℝ

attribute [local irreducible] TorusSobolev.HasOrder

theorem rhs_sub_same_state (m : ℕ) (ν : ℝ) (u f g : SmoothField) :
    rhs m ν u f - rhs m ν u g = projection (m : ℝ) (realize m (f - g)) := by
  unfold rhs
  rw [map_sub, map_sub]
  abel

/-- Exact subtraction of the physical equations, retaining the difference
of the actual physical forces. -/
theorem difference_equation (m : ℕ) (ν : ℝ) (u v f g : SmoothField) :
    (rhs m ν u f - rhs m ν v g) + mixed m v (u - v) +
      ν • viscosity m (u - v) + convection m (u - v) =
        projection (m : ℝ) (realize m (f - g)) := by
  calc
    _ = ((rhs m ν u g - rhs m ν v g) + mixed m v (u - v) +
          ν • viscosity m (u - v) + convection m (u - v)) +
        (rhs m ν u f - rhs m ν u g) := by abel
    _ = rhs m ν u f - rhs m ν u g := by
      rw [PhysicalTrajectoryUniqueness.same_force_difference_equation, zero_add]
    _ = _ := rhs_sub_same_state m ν u f g

/-- Genuine physical energy comparison with a forcing-error term. -/
theorem energy_derivative_bound {ν : ℝ} (hν : 0 ≤ ν) (u v f g : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    2 * (inner ℂ (rhs 0 ν u f - rhs 0 ν v g).val (realize 0 (u - v)).val).re ≤
      (4 * derivativeBound (v : Plane → Plane) + 1) * ‖(realize 0 (u - v)).val‖ ^ 2 +
        ‖(realize 0 (f - g)).val‖ ^ 2 := by
  have hd : ∀ p, divergence (u - v : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have heq := congrArg (fun q : Sobolev ((0 : ℕ) : ℝ) => q.val)
    (difference_equation 0 ν u v f g)
  change (rhs 0 ν u f - rhs 0 ν v g).val + (mixed 0 v (u - v)).val +
    ν • (viscosity 0 (u - v)).val + (convection 0 (u - v)).val =
      (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val at heq
  have h := physical_energy_derivative_bound 0 v (u - v : SmoothField)
    (smooth v) (smooth (u - v)) (periodic v) (periodic (u - v)) hv hd
    (rhs 0 ν u f - rhs 0 ν v g).val (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val
    (δ := 1) (by norm_num) hν
    (by simpa only [one_smul, mixed, viscosity, convection] using heq)
  have hp : ‖(projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val‖ ^ 2 ≤
      ‖(realize 0 (f - g)).val‖ ^ 2 := by
    rw [projection_underlying]
    exact pow_le_pow_left₀ (norm_nonneg _) (leray_norm_le _) 2
  simpa only [realize_apply] using h.trans (add_le_add le_rfl hp)

def differenceEnergy (u v : ℝ → SmoothField) (t : ℝ) : ℝ :=
  ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ ^ 2

def differenceEnergyDerivative (ν : ℝ) (u v f g : ℝ → SmoothField) (t : ℝ) : ℝ :=
  2 * (inner ℂ (rhs 0 ν (u t) (f t) - rhs 0 ν (v t) (g t)).val
    ((realize 0 (u t)).val - (realize 0 (v t)).val)).re

theorem differenceEnergy_hasDerivAt {ν t : ℝ} (u v f g : ℝ → SmoothField)
    (hu : HasDerivAt (fun q => realize 0 (u q)) (rhs 0 ν (u t) (f t)) t)
    (hv : HasDerivAt (fun q => realize 0 (v q)) (rhs 0 ν (v t) (g t)) t) :
    HasDerivAt (differenceEnergy u v) (differenceEnergyDerivative ν u v f g t) t := by
  have huL := ((inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hvL := ((inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv
  exact norm_sq_hasDerivAt (huL.sub hvL)

theorem differenceEnergyDerivative_le {ν D δ t : ℝ} (hν : 0 ≤ ν)
    (u v f g : ℝ → SmoothField)
    (hu : ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hD : derivativeBound (v t : Plane → Plane) ≤ D)
    (hf : ‖(realize 0 (f t - g t)).val‖ ≤ δ) :
    differenceEnergyDerivative ν u v f g t ≤ (4 * D + 1) * differenceEnergy u v t + δ ^ 2 := by
  have h := energy_derivative_bound hν (u t) (v t) (f t) (g t) hu hv
  have he : (realize 0 (u t)).val - (realize 0 (v t)).val =
      (realize 0 (u t - v t)).val := by rw [map_sub]; rfl
  unfold differenceEnergyDerivative differenceEnergy
  rw [he]
  apply h.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hf 2)

/-- Finite-switch quantitative comparison on an arbitrary interval, with
the actual initial error and a uniform actual-force error. -/
theorem curve_energy_le {ν a b D δ : ℝ} (hν : 0 ≤ ν) (hab : a ≤ b)
    (hD : 0 ≤ D) (u v f g : ℝ → SmoothField) (S : Finset ℝ)
    (huc : ContinuousOn (fun t => realize 0 (u t)) (Icc a b))
    (hvc : ContinuousOn (fun t => realize 0 (v t)) (Icc a b))
    (hud : ∀ t ∈ Ioo a b, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hvd : ∀ t ∈ Ioo a b, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt
      (fun q => realize 0 (u q)) (rhs 0 ν (u t) (f t)) t)
    (hve : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt
      (fun q => realize 0 (v q)) (rhs 0 ν (v t) (g t)) t)
    (hgrad : ∀ t ∈ Ioo a b, t ∉ S → derivativeBound (v t : Plane → Plane) ≤ D)
    (hforce : ∀ t ∈ Ioo a b, t ∉ S → ‖(realize 0 (f t - g t)).val‖ ≤ δ) :
    differenceEnergy u v b ≤ Real.exp ((4 * D + 1) * (b - a)) *
      (differenceEnergy u v a + δ ^ 2 * (b - a)) := by
  have hcu := (inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp_continuousOn huc
  have hcv := (inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp_continuousOn hvc
  apply FiniteSwitchInhomogeneousGronwall.endpoint_le S hab (by linarith) (sq_nonneg δ)
    ((hcu.sub hcv).norm.pow 2)
    (fun t ht hs => differenceEnergy_hasDerivAt u v f g (hue t ht hs) (hve t ht hs))
  exact fun t ht hs => differenceEnergyDerivative_le hν u v f g
    (hud t ht hs) (hvd t ht hs) (hgrad t ht hs) (hforce t ht hs)

end FlowAnalysis.SmoothForcedStability
