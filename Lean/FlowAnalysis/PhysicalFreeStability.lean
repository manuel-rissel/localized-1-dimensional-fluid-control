module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalDifferenceEnergy
public import FlowAnalysis.PhysicalFreeBounds

@[expose] public section

/-!
# Uniform short-time stability of the actual physical free evolution

Only the reference initial field has a high-norm bound. The other initial
field is required merely to lie within a fixed radius in the derivative
energy norm at the desired order. The unknown difference bound is derived
from the actual rescaled equation and the existing physical higher-energy
theorem. No higher norm of the perturbed initial field is assumed bounded.

After deriving those bounds, the genuine difference-energy identity gives
the exponential stability estimate with multiplicative constant one. All
constants and the positive time threshold precede the two initial fields.
-/

noncomputable section

namespace FlowAnalysis.PhysicalFreeStability

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open DerivativeEnergyNorm PhysicalDifferenceEnergy HigherEnergyEvolution HigherEnergyForcing

abbrev Plane := ℝ × ℝ

variable {ν : ℝ} (D : SmoothFreeEvolution.Data ν)

/-- The exact physical difference equation on rescaled unit time. -/
theorem rescaled_difference_equation (m : ℕ) (u v : SmoothField) (δ r : ℝ) :
    δ • differenceDerivative D m u v (δ * r) +
      mixed m (δ • D.curve v (δ * r)) (difference D u v (δ * r)) +
      δ • (ν • viscosity m (difference D u v (δ * r))) +
      δ • convection m (difference D u v (δ * r)) = 0 := by
  rw [mixed_smul_left]
  have h := congrArg (fun z : Sobolev (m : ℝ) => δ • z)
    (free_difference_equation D m u v (δ * r))
  simpa only [smul_add, smul_zero] using h

/-- A uniform bound on the unknown difference follows from the genuine
physical equations and a radius-one initial difference, by time rescaling. -/
theorem difference_norm_le (m : ℕ) (hm : 4 ≤ m) (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {M δ : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hsmall : δ ≤ smallParameterThreshold m M 0 1)
    (hbackground : ∀ t ∈ Icc (0 : ℝ) δ, ‖realize (m + 3) (D.curve v t)‖ ≤ M)
    (hstart : energyNorm m (realize m (u - v)) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) δ,
      ‖realize m (difference D u v t)‖ ≤ uniformHighBound m M 0 1 := by
  have hinit : ‖realize m (u - v)‖ ≤ 1 :=
    (norm_realize_le_energyNorm m (u - v)).trans hstart
  have hUdiv : ∀ r p, divergence (δ • D.curve v (δ * r) : SmoothField) p = 0 := by
    intro r p
    rw [ShiftedRemainderFromFree.divergence_smul, D.divergence v hv, mul_zero]
  have h := physical_high_norm_le_of_forced_sobolev_equation m hm
    (fun r => (δ • D.curve v (δ * r) : SmoothField))
    (fun r => (difference D u v (δ * r) : Plane → Plane))
    (fun r => smooth _) (fun r => smooth _) (fun r => periodic _) (fun r => periodic _)
    hUdiv (fun r => difference_divergence D u v hu hv (δ * r))
    (fun r => δ • differenceDerivative D m u v (δ * r)) (fun _ => 0)
    hM (by norm_num : (0 : ℝ) ≤ 1) hδ.le hν hsmall ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hr : t / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hδ.le, (div_le_one hδ).mpr ht.2⟩
    have he : δ * (t / δ) = t := by field_simp
    simpa only [he, realize_apply] using h (t / δ) hr
  · intro r hr
    change ‖realize (m + 3) (δ • D.curve v (δ * r))‖ ≤ M
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le]
    have hb := hbackground (δ * r) (DirectActuatorPulse.physical_time_mem hδ.le ⟨hr.1, hr.2.le⟩)
    exact (mul_le_mul_of_nonneg_left hb hδ.le).trans
      (by nlinarith : δ * M ≤ M)
  · intro r hr
    have hd := difference_hasDerivAt D m u v hu hv (mul_nonneg hδ.le hr.1)
    have hh := hd.scomp r ((hasDerivAt_id r).const_mul δ)
    simpa only [Function.comp_def, mul_one, realize_apply] using hh
  · simpa only [mul_zero, difference_initial, realize_apply] using hinit
  · intro r _
    exact rescaled_difference_equation D m u v δ r
  · intro r _
    simp only [norm_zero, le_refl]

/-- A fixed bound for the reference free trajectory, depending only on its
initial high-norm bound. -/
def referenceBound (m : ℕ) (M : ℝ) : ℝ :=
  DirectActuatorPulse.highBound (m + 3) (0 : SmoothField) M

def differenceBound (m : ℕ) (M : ℝ) : ℝ :=
  uniformHighBound m (referenceBound m M) 0 1

/-- One positive threshold works for every pair of initial fields satisfying
the fixed reference norm and radius-one difference conditions. -/
def timeThreshold (m : ℕ) (M : ℝ) : ℝ :=
  min 1 (min (DirectActuatorPulse.threshold (m + 3) (0 : SmoothField) M)
    (smallParameterThreshold m (referenceBound m M) 0 1))

def rate (m : ℕ) (M : ℝ) : ℝ :=
  stabilityRate m (referenceBound m M) (differenceBound m M)

theorem referenceBound_nonneg (m : ℕ) (M : ℝ) : 0 ≤ referenceBound m M :=
  DirectActuatorPulse.highBound_nonneg (m + 3) (0 : SmoothField) M

theorem differenceBound_nonneg (m : ℕ) (M : ℝ) : 0 ≤ differenceBound m M :=
  uniformHighBound_nonneg m (referenceBound m M) 0 1

theorem timeThreshold_pos (m : ℕ) (M : ℝ) : 0 < timeThreshold m M :=
  lt_min (by norm_num) (lt_min (DirectActuatorPulse.threshold_pos (m + 3) (0 : SmoothField) M)
    (smallParameterThreshold_pos m (referenceBound m M) 0 1))

theorem timeThreshold_le_one (m : ℕ) (M : ℝ) : timeThreshold m M ≤ 1 := min_le_left _ _

theorem rate_nonneg (m : ℕ) (M : ℝ) : 0 ≤ rate m M :=
  stabilityRate_nonneg m (referenceBound_nonneg m M) (differenceBound_nonneg m M)

/-- Actual free-flow stability, uniformly over all nearby smooth initial
fields, with no bound assumed on the unknown evolving difference. -/
theorem energy_stability (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ timeThreshold m M)
    (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (hreference : ‖realize (m + 3) v‖ ≤ M)
    (hnear : energyNorm m (realize m (u - v)) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) δ,
      energyNorm m (realize m (D.curve u t) - realize m (D.curve v t)) ≤
        Real.exp (rate m M * t) * energyNorm m (realize m u - realize m v) := by
  change δ ≤ min 1 (min _ _) at hsmall
  obtain ⟨hδone, hsmall⟩ := le_min_iff.mp hsmall
  obtain ⟨hrefSmall, hdiffSmall⟩ := le_min_iff.mp hsmall
  have href := PhysicalFreeBounds.high_norm_le D (m + 3) (by omega) hν hM hδ hrefSmall
    v hv hreference
  have hdiff := difference_norm_le D m hm u v hu hv hν
    (referenceBound_nonneg m M) hδ hδone hdiffSmall href hnear
  have hs := energy_stability_of_bounds D m hm u v hu hv hν
    (referenceBound_nonneg m M) (differenceBound_nonneg m M) href hdiff
  simpa only [difference, map_sub, rate] using hs

theorem endpoint_energy_stability (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ timeThreshold m M)
    (u v : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (hreference : ‖realize (m + 3) v‖ ≤ M)
    (hnear : energyNorm m (realize m (u - v)) ≤ 1) :
    energyNorm m (realize m (D.curve u δ) - realize m (D.curve v δ)) ≤
      Real.exp (rate m M * δ) * energyNorm m (realize m u - realize m v) :=
  energy_stability D m hm hν hM hδ hsmall u v hu hv hreference hnear δ ⟨hδ.le, le_rfl⟩

end FlowAnalysis.PhysicalFreeStability
