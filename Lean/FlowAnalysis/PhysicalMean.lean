module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEnergy
public import FlowAnalysis.SmoothCharacteristicMean
public import FlowAnalysis.GlobalBackgroundEvolution
public import FlowAnalysis.SobolevScale

@[expose] public section

/-!
# Actual physical means, their Fourier bounds, and transport cancellation

The physical mean is the actual unit-cell Bochner integral. It is identified
with the normalized quotient Haar mean and bounded by the genuine Fourier
Sobolev norm. Differentiation under the integral and divergence cancellation
give the mean-defect derivative without a derivative of the transported field.
-/

noncomputable section

namespace FlowAnalysis.PhysicalMean

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier TorusSmooth
open SobolevLens CoreTransportSobolev TorusSobolev PhysicalStress
open GlobalBackgroundEvolution SmoothParametricIntegral

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def physicalMean (v : Plane → Plane) : Plane := ∫ p in cell 1, v p

theorem continuous_integrable (v : Plane → Plane) (hv : Continuous v) :
    IntegrableOn v (cell 1) := hv.continuousOn.integrableOn_compact (isCompact_cell 1)

theorem physicalMean_fst (v : Plane → Plane) (hv : Continuous v) :
    (physicalMean v).1 = ∫ p in cell 1, (v p).1 := fst_integral (continuous_integrable v hv)

theorem physicalMean_snd (v : Plane → Plane) (hv : Continuous v) :
    (physicalMean v).2 = ∫ p in cell 1, (v p).2 := snd_integral (continuous_integrable v hv)

theorem physicalMean_add (u v : Plane → Plane) (hu : Continuous u) (hv : Continuous v) :
    physicalMean (fun p => u p + v p) = physicalMean u + physicalMean v :=
  integral_add (continuous_integrable u hu) (continuous_integrable v hv)

theorem physicalMean_sub (u v : Plane → Plane) (hu : Continuous u) (hv : Continuous v) :
    physicalMean (fun p => u p - v p) = physicalMean u - physicalMean v :=
  integral_sub (continuous_integrable u hu) (continuous_integrable v hv)

def quotient (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p k, v (p + shift 1 k) = v p) : C(Torus, Plane) where
  toFun q := ((((ofPeriodicPlanar v hv hp) 0).val q).re,
    (((ofPeriodicPlanar v hv hp) 1).val q).re)
  continuous_toFun :=
    (Complex.continuous_re.comp ((ofPeriodicPlanar v hv hp) 0).val.continuous).prodMk
      (Complex.continuous_re.comp ((ofPeriodicPlanar v hv hp) 1).val.continuous)

@[simp] theorem quotient_toTorus (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p k, v (p + shift 1 k) = v p) (p : Plane) :
    quotient v hv hp (toTorus p) = v p := rfl

theorem physicalMean_eq_haar (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p k, v (p + shift 1 k) = v p) :
    physicalMean v = ∫ q : Torus, quotient v hv hp q := by
  change (∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), v p) = _
  simpa only [zero_add, quotient_toTorus] using
    (TorusIntegration.integral_eq_cell (quotient v hv hp) (quotient v hv hp).continuous 0 0).symm

theorem fourierMean_first (n : ℕ) (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p k, v (p + shift 1 k) = v p) :
    mean (planarSobolev n v hv hp).1 0 = ((physicalMean v).1 : ℂ) := by
  rw [physicalMean_fst v hv.continuous]
  exact ActuatorMean.planarSobolev_mean_first n v hv hp

theorem fourierMean_second (n : ℕ) (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p k, v (p + shift 1 k) = v p) :
    mean (planarSobolev n v hv hp).1 1 = ((physicalMean v).2 : ℂ) := by
  rw [physicalMean_snd v hv.continuous]
  exact ActuatorMean.planarSobolev_mean_second n v hv hp

theorem norm_physicalMean_le_sobolev (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p) :
    ‖physicalMean v‖ ≤ ‖planarSobolev n v hv hp‖ := by
  have h₀ := PiLp.norm_apply_le (mean (planarSobolev n v hv hp).1) 0
  have h₁ := PiLp.norm_apply_le (mean (planarSobolev n v hv hp).1) 1
  rw [fourierMean_first] at h₀
  rw [fourierMean_second] at h₁
  simp only [Complex.norm_real] at h₀ h₁
  exact (max_le h₀ h₁).trans (TorusSobolev.mean_norm_le _ _)

theorem physicalMean_zero_iff (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p) :
    physicalMean v = 0 ↔ mean (planarSobolev n v hv hp).1 = 0 := by
  constructor
  · intro h
    apply PiLp.ext
    intro i
    fin_cases i
    · change mean (planarSobolev n v hv hp).1 0 = 0
      rw [fourierMean_first, h]
      rfl
    · change mean (planarSobolev n v hv hp).1 1 = 0
      rw [fourierMean_second, h]
      rfl
  · intro h
    apply Prod.ext
    · have hh := congrArg (fun z : FourierLeray.Coefficient => z 0) h
      change mean (planarSobolev n v hv hp).1 0 = 0 at hh
      rw [fourierMean_first] at hh
      change (physicalMean v).1 = 0
      exact Complex.ofReal_eq_zero.mp hh
    · have hh := congrArg (fun z : FourierLeray.Coefficient => z 1) h
      change mean (planarSobolev n v hv hp).1 1 = 0 at hh
      rw [fourierMean_second] at hh
      change (physicalMean v).2 = 0
      exact Complex.ofReal_eq_zero.mp hh

theorem physicalMean_eq_iterated (v : Plane → Plane) (hv : Continuous v) :
    physicalMean v = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, v (x, y) := by
  have hcell : cell 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    change ((0 ≤ x ∧ 0 ≤ y) ∧ (x ≤ 1 ∧ y ≤ 1)) ↔
      ((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1))
    tauto
  have hi := continuous_integrable v hv
  unfold physicalMean
  rw [hcell] at hi ⊢
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change (∫ y in Icc (0 : ℝ) 1, v (x, y)) = ∫ y in (0 : ℝ)..1, v (x, y)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem physicalMean_contDiff (Y : ℝ → Plane → Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => physicalMean (Y t)) := by
  let F : (ℝ × ℝ) × ℝ → Plane := fun q => Y q.1.1 (q.1.2, q.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hY.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hinner := contDiff_infty_intervalIntegral F hF 0 1
  have houter := contDiff_infty_intervalIntegral
    (fun q : ℝ × ℝ => ∫ z in (0 : ℝ)..1, F (q, z)) hinner 0 1
  have heq : (fun t => physicalMean (Y t)) =
      fun t => ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, F ((t, x), z) := by
    funext t
    exact physicalMean_eq_iterated (Y t) (slice_contDiff Y hY t).continuous
  rw [heq]
  exact houter

def defect (Y : ℝ → Plane → Plane) (m : Plane) (t : ℝ) : Plane :=
  m - physicalMean (Y t)

theorem defect_contDiff (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) :
    ContDiff ℝ (⊤ : ℕ∞) (defect Y m) :=
  contDiff_const.sub (physicalMean_contDiff Y hY)

theorem defect_eq_zero (Y : ℝ → Plane → Plane) (m : Plane) (t : ℝ)
    (hm : physicalMean (Y t) = m) : defect Y m t = 0 := by simp only [defect, hm, sub_self]

end FlowAnalysis.PhysicalMean
