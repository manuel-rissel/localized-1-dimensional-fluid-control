module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicLadyzhenskaya
public import FlowAnalysis.PhysicalTrajectoryUniqueness
public import FlowAnalysis.RoughEnergySpace

@[expose] public section

/-!
# Vector Ladyzhenskaya estimates for the actual Navier–Stokes energy

The scalar interpolation theorem is transferred to the Euclidean physical
energy density. The product maximum norm used for planar differentiation is
compared explicitly with that density and with the coordinate derivatives.
-/

noncomputable section

namespace FlowAnalysis.PhysicalLadyzhenskaya

open Set MeasureTheory Periodization PhysicalEnergy
open RealSmoothSobolev TorusSmooth SmoothSobolev SobolevLens
open TorusLaplacian TorusDerivatives TorusSolenoidal

abbrev Plane := ℝ × ℝ

theorem fderiv_fst_norm_le (u : Plane → Plane) (hu : ContDiff ℝ 1 u) (p : Plane) :
    ‖fderiv ℝ (fun q => (u q).1) p‖ ≤ ‖fderiv ℝ u p‖ := by
  rw [(hu.differentiable (by norm_num) p).hasFDerivAt.fst.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro q
  exact (norm_fst_le (fderiv ℝ u p q)).trans (ContinuousLinearMap.le_opNorm _ _)

theorem fderiv_snd_norm_le (u : Plane → Plane) (hu : ContDiff ℝ 1 u) (p : Plane) :
    ‖fderiv ℝ (fun q => (u q).2) p‖ ≤ ‖fderiv ℝ u p‖ := by
  rw [(hu.differentiable (by norm_num) p).hasFDerivAt.snd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro q
  exact (norm_snd_le (fderiv ℝ u p q)).trans (ContinuousLinearMap.le_opNorm _ _)

theorem exists_vector_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → Plane), ContDiff ℝ 1 u →
      (∀ p n, u (p + shift 1 n) = u p) →
      (∫ p in unitCell, energyDensity u p ^ 2) ≤
        C * (∫ p in unitCell, energyDensity u p) *
          ((∫ p in unitCell, energyDensity u p) +
            (∫ p in unitCell, ‖fderiv ℝ u p‖ ^ 2)) := by
  obtain ⟨C, hC, hscalar⟩ := PeriodicLadyzhenskaya.exists_scalar_constant
  refine ⟨4 * C, by positivity, ?_⟩
  intro u hu hp
  have h1 := hscalar (fun p => (u p).1) hu.fst (fun p n => congrArg Prod.fst (hp p n))
  have h2 := hscalar (fun p => (u p).2) hu.snd (fun p n => congrArg Prod.snd (hp p n))
  change (∫ p in unitCell, (u p).1 ^ 4) ≤ C * (∫ p in unitCell, (u p).1 ^ 2) *
    ((∫ p in unitCell, (u p).1 ^ 2) +
      (∫ p in unitCell, ‖fderiv ℝ (fun q => (u q).1) p‖ ^ 2)) at h1
  change (∫ p in unitCell, (u p).2 ^ 4) ≤ C * (∫ p in unitCell, (u p).2 ^ 2) *
    ((∫ p in unitCell, (u p).2 ^ 2) +
      (∫ p in unitCell, ‖fderiv ℝ (fun q => (u q).2) p‖ ^ 2)) at h2
  have hec : Continuous (energyDensity u) := (hu.continuous.fst.pow 2).add (hu.continuous.snd.pow 2)
  have hei : IntegrableOn (energyDensity u) unitCell :=
    hec.continuousOn.integrableOn_compact isCompact_Icc
  have hi1 : IntegrableOn (fun p => (u p).1 ^ 2) unitCell :=
    (hu.continuous.fst.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun p => (u p).2 ^ 2) unitCell :=
    (hu.continuous.snd.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hgd : Continuous (fun p => ‖fderiv ℝ u p‖ ^ 2) :=
    (hu.continuous_fderiv (by norm_num)).norm.pow 2
  have hgdi : IntegrableOn (fun p => ‖fderiv ℝ u p‖ ^ 2) unitCell :=
    hgd.continuousOn.integrableOn_compact isCompact_Icc
  let E : ℝ := ∫ p in unitCell, energyDensity u p
  let D : ℝ := ∫ p in unitCell, ‖fderiv ℝ u p‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg (fun p => by dsimp [energyDensity]; positivity)
  have hD : 0 ≤ D := integral_nonneg (fun p => sq_nonneg _)
  have he1 : (∫ p in unitCell, (u p).1 ^ 2) ≤ E :=
    setIntegral_mono hi1 hei (fun p => by dsimp [energyDensity]; nlinarith [sq_nonneg (u p).2])
  have he2 : (∫ p in unitCell, (u p).2 ^ 2) ≤ E :=
    setIntegral_mono hi2 hei (fun p => by dsimp [energyDensity]; nlinarith [sq_nonneg (u p).1])
  have hd1 : (∫ p in unitCell, ‖fderiv ℝ (fun q => (u q).1) p‖ ^ 2) ≤ D := by
    apply setIntegral_mono
      (((hu.fst.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc) hgdi
    intro p
    exact pow_le_pow_left₀ (norm_nonneg _) (fderiv_fst_norm_le u hu p) 2
  have hd2 : (∫ p in unitCell, ‖fderiv ℝ (fun q => (u q).2) p‖ ^ 2) ≤ D := by
    apply setIntegral_mono
      (((hu.snd.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc) hgdi
    intro p
    exact pow_le_pow_left₀ (norm_nonneg _) (fderiv_snd_norm_le u hu p) 2
  have h1' : (∫ p in unitCell, (u p).1 ^ 4) ≤ C * E * (E + D) := by
    apply h1.trans
    gcongr
  have h2' : (∫ p in unitCell, (u p).2 ^ 4) ≤ C * E * (E + D) := by
    apply h2.trans
    gcongr
  have hi14 : IntegrableOn (fun p => (u p).1 ^ 4) unitCell :=
    (hu.continuous.fst.pow 4).continuousOn.integrableOn_compact isCompact_Icc
  have hi24 : IntegrableOn (fun p => (u p).2 ^ 4) unitCell :=
    (hu.continuous.snd.pow 4).continuousOn.integrableOn_compact isCompact_Icc
  calc
    (∫ p in unitCell, energyDensity u p ^ 2) ≤
        ∫ p in unitCell, 2 * ((u p).1 ^ 4 + (u p).2 ^ 4) := by
      apply setIntegral_mono ((hec.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        ((hi14.add hi24).const_mul 2)
      intro p
      dsimp [energyDensity]
      nlinarith [sq_nonneg ((u p).1 ^ 2 - (u p).2 ^ 2)]
    _ = 2 * ((∫ p in unitCell, (u p).1 ^ 4) + (∫ p in unitCell, (u p).2 ^ 4)) := by
      rw [integral_const_mul, integral_add hi14 hi24]
    _ ≤ (4 * C) * E * (E + D) := by nlinarith only [h1', h2']

/-- The two genuine coordinate derivative energies used by the viscous
identity, with precisely the same normalization as the trajectory energy. -/
def gradientEnergy (u : SmoothField) : ℝ :=
  ‖coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) 0‖ ^ 2 +
    ‖coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) 1‖ ^ 2

theorem gradientEnergy_nonneg (u : SmoothField) : 0 ≤ gradientEnergy u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def coordinateField (u : SmoothField) (j : Fin 2) : SmoothField :=
  ⟨planarDirectional u (DistributionAffine2D.coordinateDirection j),
    planarDirectional_contDiff u (smooth u) _,
    planarDirectional_periodic u (periodic u) _⟩

theorem coordinateField_l2 (u : SmoothField) (j : Fin 2) :
    (realize 0 (coordinateField u j)).val =
      coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) j := by
  change vectorL2 (ofPeriodicPlanar
    (planarDirectional u (DistributionAffine2D.coordinateDirection j)) _ _) = _
  rw [← vectorDirectional_ofPeriodicPlanar]
  rfl

theorem coordinateField_energy (u : SmoothField) (j : Fin 2) :
    ‖coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) j‖ ^ 2 =
      ∫ p in unitCell, energyDensity (coordinateField u j) p := by
  rw [← coordinateField_l2]
  exact physicalL2_norm_sq (coordinateField u j) (smooth _) (periodic _)

theorem opNorm_sq_le_coordinates (L : Plane →L[ℝ] Plane) :
    ‖L‖ ^ 2 ≤ 2 * ((L (1, 0)).1 ^ 2 + (L (1, 0)).2 ^ 2 +
      ((L (0, 1)).1 ^ 2 + (L (0, 1)).2 ^ 2)) := by
  have hb : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro q
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by
      ext <;> simp
    have hLq := congrArg L hq
    simp only [map_add, map_smul] at hLq
    rw [hLq]
    calc
      _ ≤ ‖q.1 • L (1, 0)‖ + ‖q.2 • L (0, 1)‖ := norm_add_le _ _
      _ = ‖q.1‖ * ‖L (1, 0)‖ + ‖q.2‖ * ‖L (0, 1)‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖q‖ * ‖L (1, 0)‖ + ‖q‖ * ‖L (0, 1)‖ := by
        gcongr
        · exact norm_fst_le q
        · exact norm_snd_le q
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h0 := plane_norm_sq_le_dot_self (L (1, 0))
  have h1 := plane_norm_sq_le_dot_self (L (0, 1))
  simp only [dot, ← sq] at h0 h1
  nlinarith only [hs, h0, h1, sq_nonneg (‖L (1, 0)‖ - ‖L (0, 1)‖)]

theorem operatorGradientEnergy_le (u : SmoothField) :
    (∫ p in unitCell, ‖fderiv ℝ (u : Plane → Plane) p‖ ^ 2) ≤ 2 * gradientEnergy u := by
  have hi (j : Fin 2) : IntegrableOn (energyDensity (coordinateField u j)) unitCell :=
    (energyDensity_contDiff (smooth _)).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hdi : IntegrableOn (fun p => ‖fderiv ℝ (u : Plane → Plane) p‖ ^ 2) unitCell :=
    (((smooth u).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  have hm := setIntegral_mono hdi (((hi 0).add (hi 1)).const_mul 2)
    (fun p => (show ‖fderiv ℝ (u : Plane → Plane) p‖ ^ 2 ≤
      2 * (energyDensity (coordinateField u 0) p + energyDensity (coordinateField u 1) p) by
        simpa only [energyDensity, coordinateField, planarDirectional,
          DistributionAffine2D.coordinateDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] using opNorm_sq_le_coordinates (fderiv ℝ (u : Plane → Plane) p)))
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (hi 0) (hi 1),
    ← coordinateField_energy, ← coordinateField_energy] at hm
  exact hm

/-- Vector interpolation in the exact L2 and viscous-gradient energies
already used by the Navier–Stokes trajectory identities. -/
theorem exists_physical_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothField,
      (∫ p in unitCell, energyDensity u p ^ 2) ≤
        C * ‖(realize 0 u).val‖ ^ 2 * (‖(realize 0 u).val‖ ^ 2 + gradientEnergy u) := by
  obtain ⟨C, hC, hb⟩ := exists_vector_constant
  refine ⟨2 * C, by positivity, ?_⟩
  intro u
  have h := hb u ((smooth u).of_le (by simp)) (periodic u)
  have hnorm := physicalL2_norm_sq u (smooth u) (periodic u)
  change ‖(realize 0 u).val‖ ^ 2 = _ at hnorm
  rw [← hnorm] at h
  have hg := operatorGradientEnergy_le u
  have hbound : (∫ p in unitCell, ‖fderiv ℝ (u : Plane → Plane) p‖ ^ 2) ≤
      2 * gradientEnergy u := hg
  have hCen := mul_nonneg hC (sq_nonneg ‖(realize 0 u).val‖)
  have hm := mul_le_mul_of_nonneg_left hbound hCen
  nlinarith only [h, hm, mul_nonneg hCen (sq_nonneg ‖(realize 0 u).val‖)]

end FlowAnalysis.PhysicalLadyzhenskaya
