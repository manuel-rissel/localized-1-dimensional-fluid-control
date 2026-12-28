module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughEnergyBalance
public import FlowAnalysis.PeriodWeakTimeIntegral

@[expose] public section

/-!
# Actual native period-L energy and gradient dissipation

The spatial derivatives below are taken on the literal physical fields
before their quotient L2 realization.  Their amplitude-free pullbacks are
identified with the existing genuine unit coordinate derivatives.  Thus
native gradient dissipation has no amplitude factor under velocity scaling,
while native Haar energy and power have factor L².  The energy identity and
viscous integrability then hold for every native rough trajectory, including
its rough initial time and every finite switch.  Ordinary-volume versions
are identified with the actual spatial integrals.
-/

noncomputable section

namespace FlowAnalysis.PeriodEnergyBalance

open Set MeasureTheory PeriodGeometry PeriodRealSobolev TorusSobolev
open TorusFourier TorusSmooth SobolevLens PhysicalEnergy TorusSolenoidal
open PeriodWeakTimeIntegral
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Actual physical coordinate differentiation, before quotient realization. -/
def coordinateField {L : ℝ} (u : Field L) (j : Fin 2) : Field L :=
  ⟨planarDirectional u (DistributionAffine2D.coordinateDirection j),
    planarDirectional_contDiff u (PeriodGeometry.smooth u) _, by
      intro p n
      unfold planarDirectional
      rw [← fderiv_comp_add_right]
      congr 2
      exact funext (fun q => PeriodGeometry.periodic u q n)⟩

@[simp] theorem coordinateField_apply {L : ℝ} (u : Field L) (j : Fin 2) (p : Plane) :
    (coordinateField u j : Plane → Plane) p =
      fderiv ℝ (u : Plane → Plane) p (DistributionAffine2D.coordinateDirection j) := rfl

private def unitCoordinateField (u : RealSmoothSobolev.SmoothField) (j : Fin 2) :
    RealSmoothSobolev.SmoothField :=
  ⟨planarDirectional u (DistributionAffine2D.coordinateDirection j),
    planarDirectional_contDiff u (RealSmoothSobolev.smooth u) _,
    planarDirectional_periodic u (RealSmoothSobolev.periodic u) _⟩

private theorem unitCoordinateField_l2 (u : RealSmoothSobolev.SmoothField) (j : Fin 2) :
    (RealSmoothSobolev.realize 0 (unitCoordinateField u j)).val =
      coordinateL2 (ofPeriodicPlanar u (RealSmoothSobolev.smooth u)
        (RealSmoothSobolev.periodic u)) j := by
  change vectorL2 (ofPeriodicPlanar
    (planarDirectional u (DistributionAffine2D.coordinateDirection j)) _ _) = _
  rw [← vectorDirectional_ofPeriodicPlanar]
  rfl

private theorem pullback_coordinateField_rescale {L : ℝ} (hL : 0 < L)
    (u : RealSmoothSobolev.SmoothField) (j : Fin 2) :
    PeriodGeometry.pullback hL (coordinateField (PeriodGeometry.rescale hL u) j) =
      unitCoordinateField u j := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (PeriodGeometry.rescale hL u : Plane → Plane) (L • p)
    (DistributionAffine2D.coordinateDirection j) = _
  rw [PeriodDifferential.fderiv_rescale, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  rfl

/-- The actual native physical gradient L2 class is identified with the
unit coordinate derivative, with no amplitude or frequency convention left
implicit. -/
theorem coordinateL2_normalize {L : ℝ} (hL : 0 < L) (u : Field L) (j : Fin 2) :
    PeriodL2.pullback hL (PeriodL2.smooth hL (coordinateField u j)) =
      coordinateL2 (ofPeriodicPlanar ((PeriodGeometry.rescale hL).symm u)
        (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)) j := by
  obtain ⟨v, rfl⟩ := (PeriodGeometry.rescale hL).surjective u
  rw [(PeriodGeometry.rescale hL).symm_apply_apply,
    PeriodL2.pullback_smooth hL (coordinateField (PeriodGeometry.rescale hL v) j) 0]
  change (RealSmoothSobolev.realize 0
    (PeriodGeometry.pullback hL (coordinateField (PeriodGeometry.rescale hL v) j))).val = _
  rw [pullback_coordinateField_rescale, unitCoordinateField_l2]

theorem underlying_norm_normalize {L : ℝ} (hL : 0 < L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    ‖u.val‖ = L * ‖(normalize hL ((0 : ℕ) : ℝ) u).val‖ := by
  have h := congrArg (fun z : Sobolev ((0 : ℕ) : ℝ) => z.val)
    (coordinate_rescale hL ((0 : ℕ) : ℝ) (normalize hL ((0 : ℕ) : ℝ) u))
  rw [rescale_normalize] at h
  change PeriodL2.pullback hL u.val = L • (normalize hL ((0 : ℕ) : ℝ) u).val at h
  rw [← (PeriodL2.pullback hL).norm_map u.val, h, norm_smul, Real.norm_eq_abs, abs_of_pos hL]

theorem underlying_energy_normalize {L : ℝ} (hL : 0 < L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    ‖u.val‖ ^ 2 = L ^ 2 * ‖(normalize hL ((0 : ℕ) : ℝ) u).val‖ ^ 2 := by
  rw [underlying_norm_normalize, mul_pow]

section Trajectory

variable {L : ℝ} {hL : 0 < L} {r ν T : ℝ} {E : Submodule ℝ (Field L)}
  {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
  (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y)

def energy (t : ℝ) : ℝ := ‖(w.state t).val‖ ^ 2

def power (t : ℝ) : ℝ := 2 * testPair hL (w.force t) (w.state t)

/-- The actual coordinate gradient energies in the native physical L2 space. -/
def dissipation (t : ℝ) : ℝ :=
  ‖PeriodL2.smooth hL (coordinateField (w.smoothState t) 0)‖ ^ 2 +
    ‖PeriodL2.smooth hL (coordinateField (w.smoothState t) 1)‖ ^ 2

theorem energy_normalize (t : ℝ) :
    energy w t = L ^ 2 * RoughEnergyBalance.energy (normalizedTrajectory hL w) t :=
  underlying_energy_normalize hL (w.state t)

theorem power_normalize (t : ℝ) :
    power w t = L ^ 2 * RoughEnergyBalance.power (normalizedTrajectory hL w) t := by
  rw [power, testPair_normalize]
  change 2 * (L ^ 2 * RoughWeakTimeIntegral.testPair
      ((PeriodGeometry.rescale hL).symm (w.force t))
      (normalize hL ((0 : ℕ) : ℝ) (w.state t))) =
    L ^ 2 * (2 * RoughWeakTimeIntegral.testPair
      ((PeriodGeometry.rescale hL).symm (w.force t))
      (normalize hL ((0 : ℕ) : ℝ) (w.state t)))
  ring

theorem dissipation_normalize (t : ℝ) :
    dissipation w t = RoughEnergyBalance.dissipation (normalizedTrajectory hL w) t := by
  rw [dissipation, ← (PeriodL2.pullback hL).norm_map
    (PeriodL2.smooth hL (coordinateField (w.smoothState t) 0)),
    ← (PeriodL2.pullback hL).norm_map
    (PeriodL2.smooth hL (coordinateField (w.smoothState t) 1)),
    coordinateL2_normalize, coordinateL2_normalize]
  rfl

theorem energy_continuous : Continuous (energy w) :=
  (((PeriodRealSobolev.inclusion hL ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp
    w.state_continuous).norm).pow 2

theorem dissipation_nonneg (t : ℝ) : 0 ≤ dissipation w t := by
  unfold dissipation
  positivity

theorem power_intervalIntegrable : IntervalIntegrable (power w) volume 0 T := by
  have h := (RoughEnergyBalance.power_intervalIntegrable (normalizedTrajectory hL w)).const_mul
    (L ^ 2)
  have he : power w = fun t => L ^ 2 * RoughEnergyBalance.power (normalizedTrajectory hL w) t :=
    funext (power_normalize w)
  rw [he]
  exact h

/-- Unweighted actual physical gradient energy is integrable for positive
viscosity, with no such regularity included in the native trajectory input. -/
theorem dissipation_intervalIntegrable (hν : 0 < ν) :
    IntervalIntegrable (dissipation w) volume 0 T := by
  have he : dissipation w = RoughEnergyBalance.dissipation (normalizedTrajectory hL w) :=
    funext (dissipation_normalize w)
  rw [he]
  exact RoughEnergyBalance.dissipation_intervalIntegrable (normalizedTrajectory hL w)
    (div_pos hν (sq_pos_of_pos hL))

theorem viscousLoss_intervalIntegrable (hν : 0 ≤ ν) :
    IntervalIntegrable (fun t => 2 * ν * dissipation w t) volume 0 T := by
  have h := (RoughEnergyBalance.viscousLoss_intervalIntegrable (normalizedTrajectory hL w)
    (div_nonneg hν (sq_nonneg L))).const_mul (L ^ 2)
  convert h using 1
  funext t
  rw [dissipation_normalize]
  field_simp

/-- Exact native Haar energy balance from the rough initial trace through
all finite switches. The dissipative term uses the actual physical gradients. -/
theorem energy_balance (hν : 0 ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy w t + 2 * ν * (∫ q in (0 : ℝ)..t, dissipation w q) =
      ‖x.val‖ ^ 2 + ∫ q in (0 : ℝ)..t, power w q := by
  have h := congrArg (fun z : ℝ => L ^ 2 * z)
    (RoughEnergyBalance.energy_balance (normalizedTrajectory hL w)
      (div_nonneg hν (sq_nonneg L)) ht)
  rw [energy_normalize, underlying_energy_normalize hL x]
  simp_rw [dissipation_normalize, power_normalize]
  rw [intervalIntegral.integral_const_mul]
  have hc (D : ℝ) : L ^ 2 * (2 * (ν / L ^ 2) * D) = 2 * ν * D := by field_simp
  simpa only [mul_add, hc] using h

theorem dissipation_integrableOn (hν : 0 < ν) :
    IntegrableOn (dissipation w) (Icc 0 T) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mp
    (dissipation_intervalIntegrable w hν)

theorem energy_integrableOn : IntegrableOn (energy w) (Icc 0 T) :=
  (energy_continuous w).continuousOn.integrableOn_compact isCompact_Icc

def volumeEnergy (t : ℝ) : ℝ := L ^ 2 * energy w t

def volumePower (t : ℝ) : ℝ := L ^ 2 * power w t

def volumeDissipation (t : ℝ) : ℝ := L ^ 2 * dissipation w t

/-- Actual ordinary-volume L2 energy of the rough state. -/
theorem volumeEnergy_integral (t : ℝ) :
    volumeEnergy w t =
      ∑ i : Fin 2, ∫ q, ‖(w.state t).val i q‖ ^ 2 ∂PeriodVolumeNormalization.volume hL := by
  rw [volumeEnergy, energy, PeriodL2.norm_sq_component_integrals]
  simp only [PeriodVolumeNormalization.integral_volume, smul_eq_mul, Finset.mul_sum]

theorem volumePower_pairing (t : ℝ) :
    volumePower w t = 2 * volumeTestPair hL (w.force t) (w.state t) := by
  rw [volumePower, power, volumeTestPair_apply]
  ring

/-- Ordinary-volume dissipation integrates precisely the actual native
physical derivative L2 representatives in both coordinate directions. -/
theorem volumeDissipation_integral (t : ℝ) :
    volumeDissipation w t =
      ∑ j : Fin 2, ∑ i : Fin 2,
        ∫ q, ‖PeriodL2.smooth hL (coordinateField (w.smoothState t) j) i q‖ ^ 2
          ∂PeriodVolumeNormalization.volume hL := by
  rw [volumeDissipation, dissipation]
  rw [PeriodL2.norm_sq_component_integrals, PeriodL2.norm_sq_component_integrals]
  simp only [PeriodVolumeNormalization.integral_volume, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem volumeDissipation_intervalIntegrable (hν : 0 < ν) :
    IntervalIntegrable (volumeDissipation w) volume 0 T :=
  (dissipation_intervalIntegrable w hν).const_mul (L ^ 2)

theorem volumePower_intervalIntegrable : IntervalIntegrable (volumePower w) volume 0 T :=
  (power_intervalIntegrable w).const_mul (L ^ 2)

/-- Energy balance with ordinary spatial volume, including the actual
rough initial energy and actual physical gradient dissipation. -/
theorem volume_energy_balance (hν : 0 ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volumeEnergy w t + 2 * ν * (∫ q in (0 : ℝ)..t, volumeDissipation w q) =
      (∑ i : Fin 2, ∫ q, ‖x.val i q‖ ^ 2 ∂PeriodVolumeNormalization.volume hL) +
        ∫ q in (0 : ℝ)..t, volumePower w q := by
  have h := congrArg (fun z : ℝ => L ^ 2 * z) (energy_balance w hν ht)
  simp only [volumeEnergy, volumeDissipation, volumePower,
    intervalIntegral.integral_const_mul, PeriodVolumeNormalization.integral_volume,
    smul_eq_mul, ← Finset.mul_sum, ← PeriodL2.norm_sq_component_integrals]
  nlinarith [h]

end Trajectory

end FlowAnalysis.PeriodEnergyBalance
