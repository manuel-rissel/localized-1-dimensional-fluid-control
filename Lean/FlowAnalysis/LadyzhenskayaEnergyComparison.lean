module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalLadyzhenskaya
public import FlowAnalysis.IntegrableCoefficientGronwall

@[expose] public section

/-!
# Dissipative difference-energy bounds with an integrable coefficient

The background velocity enters only through its actual first-derivative
L2 energy. Ladyzhenskaya interpolation and Young's inequality absorb the
difference gradient in the Navier–Stokes viscosity term.
-/

noncomputable section

set_option maxHeartbeats 200000

namespace FlowAnalysis.LadyzhenskayaEnergyComparison

open Set Filter MeasureTheory Periodization PhysicalEnergy PhysicalLadyzhenskaya
open RealSmoothSobolev PhysicalStress PhysicalScaling PhysicalQuadratic ViscousProfiles
open SobolevLens TorusSobolev TorusFourier PhysicalEnergyEvolution CoreTransportSobolev
open scoped Topology

abbrev Plane := ℝ × ℝ

attribute [local irreducible] TorusSobolev.HasOrder

def constant : ℝ := Classical.choose exists_physical_constant

theorem constant_nonneg : 0 ≤ constant := (Classical.choose_spec exists_physical_constant).1

theorem interpolation (u : SmoothField) :
    (∫ p in unitCell, energyDensity u p ^ 2) ≤ constant *
      ‖(realize 0 u).val‖ ^ 2 * (‖(realize 0 u).val‖ ^ 2 + gradientEnergy u) :=
  (Classical.choose_spec exists_physical_constant).2 u

theorem cell_cauchy (f g : Plane → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfn : ∀ p, 0 ≤ f p) (hgn : ∀ p, 0 ≤ g p) :
    (∫ p in unitCell, f p * g p) ^ 2 ≤
      (∫ p in unitCell, f p ^ 2) * (∫ p in unitCell, g p ^ 2) := by
  have hmf : MemLp f 2 (volume.restrict unitCell) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable.restrict).mpr
      ((hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hmg : MemLp g 2 (volume.restrict unitCell) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable.restrict).mpr
      ((hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict unitCell)
    (f := f) (g := g) (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ hfn) (ae_of_all _ hgn)
    (by norm_num only [ENNReal.ofReal_ofNat]; exact hmf)
    (by norm_num only [ENNReal.ofReal_ofNat]; exact hmg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hleft : 0 ≤ ∫ p in unitCell, f p * g p :=
    integral_nonneg (fun p => mul_nonneg (hfn p) (hgn p))
  have hs := pow_le_pow_left₀ hleft h 2
  have hf2 : 0 ≤ ∫ p in unitCell, f p ^ 2 := integral_nonneg (fun p => sq_nonneg _)
  have hg2 : 0 ≤ ∫ p in unitCell, g p ^ 2 := integral_nonneg (fun p => sq_nonneg _)
  simpa only [mul_pow, Real.sq_sqrt hf2, Real.sq_sqrt hg2] using hs


theorem background_pointwise (U w : SmoothField) (p : Plane) :
    |dot (transport w U p) ((w : Plane → Plane) p)| ≤
      2 * ‖fderiv ℝ (U : Plane → Plane) p‖ * energyDensity w p := by
  have ht := ContinuousLinearMap.le_opNorm (fderiv ℝ (U : Plane → Plane) p) ((w : Plane → Plane) p)
  have he : ‖(w : Plane → Plane) p‖ ^ 2 ≤ energyDensity w p := by
    simpa only [energyDensity, dot, ← sq] using plane_norm_sq_le_dot_self ((w : Plane → Plane) p)
  calc
    _ ≤ 2 * ‖transport w U p‖ * ‖(w : Plane → Plane) p‖ := abs_dot_le_two_norm_mul _ _
    _ ≤ 2 * ‖fderiv ℝ (U : Plane → Plane) p‖ * ‖(w : Plane → Plane) p‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg ((w : Plane → Plane) p))
      simpa only [transport, pow_two, mul_assoc] using hm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)


theorem background_pairing_sq (U w : SmoothField) :
    (∫ p in unitCell, dot (transport w U p) ((w : Plane → Plane) p)) ^ 2 ≤
      (8 * constant * gradientEnergy U) * ‖(realize 0 w).val‖ ^ 2 *
        (‖(realize 0 w).val‖ ^ 2 + gradientEnergy w) := by
  let f : Plane → ℝ := fun p => ‖fderiv ℝ (U : Plane → Plane) p‖
  let g : Plane → ℝ := energyDensity w
  have hf : Continuous f := ((smooth U).continuous_fderiv (by simp)).norm
  have hg : Continuous g := (energyDensity_contDiff (smooth w)).continuous
  have hfn : ∀ p, 0 ≤ f p := fun p => norm_nonneg _
  have hgn : ∀ p, 0 ≤ g p := fun p => by dsimp [g, energyDensity]; positivity
  have hq : |∫ p in unitCell, dot (transport w U p) ((w : Plane → Plane) p)| ≤
      2 * ∫ p in unitCell, f p * g p := by
    calc
      _ ≤ ∫ p in unitCell, |dot (transport w U p) ((w : Plane → Plane) p)| := abs_integral_le_integral_abs
      _ ≤ ∫ p in unitCell, 2 * (f p * g p) := by
        apply setIntegral_mono
          (((dot_contDiff (transport_contDiff (smooth w) (smooth U)) (smooth w)).continuous.abs).continuousOn.integrableOn_compact isCompact_Icc)
          ((continuous_const.mul (hf.mul hg)).continuousOn.integrableOn_compact isCompact_Icc)
        intro p
        change |dot (transport w U p) ((w : Plane → Plane) p)| ≤
          2 * (‖fderiv ℝ (U : Plane → Plane) p‖ * energyDensity w p)
        rw [← mul_assoc]
        exact background_pointwise U w p
      _ = _ := integral_const_mul _ _
  have hq2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hq2
  have hc := cell_cauchy f g hf hg hfn hgn
  have hU := operatorGradientEnergy_le U
  have hw := interpolation w
  have hUn : 0 ≤ gradientEnergy U := gradientEnergy_nonneg U
  have hgi : 0 ≤ ∫ p in unitCell, g p ^ 2 := integral_nonneg (fun p => sq_nonneg _)
  have hc2 : (∫ p in unitCell, f p ^ 2) * (∫ p in unitCell, g p ^ 2) ≤
      (2 * gradientEnergy U) * (constant * ‖(realize 0 w).val‖ ^ 2 *
        (‖(realize 0 w).val‖ ^ 2 + gradientEnergy w)) := by
    exact mul_le_mul hU hw hgi (by positivity)
  calc
    _ ≤ 4 * (∫ p in unitCell, f p * g p) ^ 2 := by
      convert hq2 using 1
      ring
    _ ≤ 4 * ((∫ p in unitCell, f p ^ 2) * (∫ p in unitCell, g p ^ 2)) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 4 * ((2 * gradientEnergy U) * (constant * ‖(realize 0 w).val‖ ^ 2 *
        (‖(realize 0 w).val‖ ^ 2 + gradientEnergy w))) :=
      mul_le_mul_of_nonneg_left hc2 (by norm_num)
    _ = _ := by ring

end FlowAnalysis.LadyzhenskayaEnergyComparison
