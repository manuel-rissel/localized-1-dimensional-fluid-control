module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevLens
public import FlowAnalysis.TorusWeakDivergence

@[expose] public section

/-!
# Actual smooth solenoidality and constant directional derivatives

The scalar divergence is formed from the actual coordinate derivatives of
smooth quotient fields. Its genuine Fourier coefficient identifies physical
zero divergence with the constraint fixed by the actual Leray projection.
Constant directional derivatives are likewise actual planar derivatives,
and their Fourier formula proves that they preserve this constraint. The
final statements concern actual periodic planar fields embedded in H^m.
No controlled evolution or availability premise is hidden in these results.
-/

noncomputable section

namespace FlowAnalysis.TorusSolenoidal

open Set MeasureTheory TorusFourier FourierLeray TorusSmooth TorusDerivatives
open SmoothSobolev TorusSobolev

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual scalar divergence of a smooth quotient vector field. -/
def divergenceScalar (u : SmoothVector) : SmoothScalar :=
  TorusSmooth.add (derivative (u 0) 0) (derivative (u 1) 1)

theorem divergenceScalar_pullback (u : SmoothVector) (p : Plane) :
    pullback (divergenceScalar u).val p =
      fderiv ℝ (pullback (u 0).val) p (1, 0) +
      fderiv ℝ (pullback (u 1).val) p (0, 1) := rfl

/-- Physical divergence has the expected genuine Fourier coefficient,
including at the zero frequency. -/
theorem divergenceScalar_fourier (u : SmoothVector) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (divergenceScalar u).val k =
      (2 * (Real.pi : ℂ) * Complex.I) * frequencyDivergence k (fourier (vectorL2 u) k) := by
  change UnitAddTorus.mFourierCoeff
    ((derivative (u 0) 0).val + (derivative (u 1) 1).val) k = _
  rw [mFourierCoeff_add, mFourierCoeff_derivative, mFourierCoeff_derivative]
  simp only [frequencyDivergence, Fin.sum_univ_two, vectorL2_fourier_component, symbol]
  ring

/-- The actual pointwise divergence condition on the planar pullback. -/
def HasZeroDivergence (u : SmoothVector) : Prop :=
  ∀ p : Plane, fderiv ℝ (pullback (u 0).val) p (1, 0) +
    fderiv ℝ (pullback (u 1).val) p (0, 1) = 0

theorem divergenceScalar_val_eq_zero (u : SmoothVector) (hu : HasZeroDivergence u) :
    (divergenceScalar u).val = 0 := by
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  exact hu p

theorem frequencyDivergence_eq_zero (u : SmoothVector) (hu : HasZeroDivergence u)
    (k : Frequency) : frequencyDivergence k (fourier (vectorL2 u) k) = 0 := by
  have h := divergenceScalar_fourier u k
  rw [divergenceScalar_val_eq_zero u hu] at h
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  apply (mul_eq_zero.mp ?_).resolve_left hc
  simpa only [UnitAddTorus.mFourierCoeff, ContinuousMap.zero_apply,
    smul_zero, integral_zero] using h.symm

/-- The actual Leray projector fixes a physically divergence-free smooth
quotient field, with its mean left unchanged. -/
theorem leray_vectorL2_of_divergence_zero (u : SmoothVector) (hu : HasZeroDivergence u) :
    leray (vectorL2 u) = vectorL2 u :=
  (leray_eq_self_iff _).mpr (frequencyDivergence_eq_zero u hu)

theorem projection_ofSmoothVector_of_divergence_zero (m : ℕ) (u : SmoothVector)
    (hu : HasZeroDivergence u) :
    projection (m : ℝ) (ofSmoothVector m u) = ofSmoothVector m u := by
  apply Subtype.ext
  exact leray_vectorL2_of_divergence_zero u hu

/-- A constant directional derivative, constructed before Fourier analysis. -/
def scalarDirectional (f : SmoothScalar) (d : Plane) : SmoothScalar :=
  ofPeriodic (fun p => fderiv ℝ (pullback f.val) p d)
    ((ContinuousLinearMap.apply ℝ ℂ d).contDiff.comp (f.property.fderiv_right (by simp)))
    (fun p n => congrArg (fun A : Plane →L[ℝ] ℂ => A d)
      (fderiv_shift (pullback_shift f.val) p n))

@[simp] theorem scalarDirectional_pullback (f : SmoothScalar) (d : Plane) :
    pullback (scalarDirectional f d).val = fun p => fderiv ℝ (pullback f.val) p d := rfl

theorem scalarDirectional_val (f : SmoothScalar) (d : Plane) :
    (scalarDirectional f d).val =
      (d.1 : ℂ) • (derivative f 0).val + (d.2 : ℂ) • (derivative f 1).val := by
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  change fderiv ℝ (pullback f.val) p d =
    (d.1 : ℂ) * fderiv ℝ (pullback f.val) p (1, 0) +
      (d.2 : ℂ) * fderiv ℝ (pullback f.val) p (0, 1)
  simpa only [Complex.real_smul] using PhysicalStress.clm_apply_coordinates
    (fderiv ℝ (pullback f.val) p) d

theorem mFourierCoeff_smul (c : ℂ) (f : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (c • f) k = c * UnitAddTorus.mFourierCoeff f k := by
  simp only [UnitAddTorus.mFourierCoeff, ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
  exact integral_const_mul _ _

def directionalSymbol (k : Frequency) (d : Plane) : ℂ :=
  (d.1 : ℂ) * symbol k 0 + (d.2 : ℂ) * symbol k 1

theorem scalarDirectional_fourier (f : SmoothScalar) (d : Plane) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (scalarDirectional f d).val k =
      directionalSymbol k d * UnitAddTorus.mFourierCoeff f.val k := by
  rw [scalarDirectional_val, mFourierCoeff_add, mFourierCoeff_smul, mFourierCoeff_smul,
    mFourierCoeff_derivative, mFourierCoeff_derivative]
  unfold directionalSymbol
  ring

def vectorDirectional (u : SmoothVector) (d : Plane) : SmoothVector :=
  fun i => scalarDirectional (u i) d

@[simp] theorem vectorDirectional_pullback (u : SmoothVector) (d : Plane) (i : Fin 2) :
    pullback (vectorDirectional u d i).val = fun p => fderiv ℝ (pullback (u i).val) p d := rfl

theorem vectorDirectional_fourier (u : SmoothVector) (d : Plane) (k : Frequency) :
    fourier (vectorL2 (vectorDirectional u d)) k =
      directionalSymbol k d • fourier (vectorL2 u) k := by
  ext i
  rw [vectorL2_fourier_component]
  change UnitAddTorus.mFourierCoeff (scalarDirectional (u i) d).val k =
    directionalSymbol k d * fourier (vectorL2 u) k i
  rw [scalarDirectional_fourier, vectorL2_fourier_component]

theorem frequencyDivergence_smul (k : Frequency) (c : ℂ) (v : Coefficient) :
    frequencyDivergence k (c • v) = c * frequencyDivergence k v := by
  simp only [frequencyDivergence, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Constant directional differentiation preserves the actual Fourier
solenoidal constraint already derived from physical divergence. -/
theorem vectorDirectional_frequencyDivergence (u : SmoothVector) (hu : HasZeroDivergence u)
    (d : Plane) (k : Frequency) :
    frequencyDivergence k (fourier (vectorL2 (vectorDirectional u d)) k) = 0 := by
  rw [vectorDirectional_fourier, frequencyDivergence_smul, frequencyDivergence_eq_zero u hu,
    mul_zero]

theorem leray_vectorDirectional (u : SmoothVector) (hu : HasZeroDivergence u) (d : Plane) :
    leray (vectorL2 (vectorDirectional u d)) = vectorL2 (vectorDirectional u d) :=
  (leray_eq_self_iff _).mpr (vectorDirectional_frequencyDivergence u hu d)

/-- The actual spatial directional derivative as an H^m element. -/
def directionalSobolev (m : ℕ) (u : SmoothVector) (d : Plane) : Sobolev (m : ℝ) :=
  ofSmoothVector m (vectorDirectional u d)

@[simp] theorem directionalSobolev_underlying (m : ℕ) (u : SmoothVector) (d : Plane) :
    (directionalSobolev m u d).1 = vectorL2 (vectorDirectional u d) := rfl

theorem projection_directionalSobolev (m : ℕ) (u : SmoothVector)
    (hu : HasZeroDivergence u) (d : Plane) :
    projection (m : ℝ) (directionalSobolev m u d) = directionalSobolev m u d := by
  apply Subtype.ext
  exact leray_vectorDirectional u hu d

/-- Real complexification commutes with the actual first derivative. -/
theorem fderiv_complexify {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (d : Plane) :
    fderiv ℝ (fun q => (f q : ℂ)) p d = (fderiv ℝ f p d : ℂ) := by
  exact congrArg (fun A : Plane →L[ℝ] ℂ => A d)
    (Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

theorem ofPeriodicPlanar_divergence (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane) :
    pullback (divergenceScalar (SobolevLens.ofPeriodicPlanar u hu hp)).val p =
      (PhysicalStress.divergence u p : ℂ) := by
  change fderiv ℝ (fun q => ((u q).1 : ℂ)) p (1, 0) +
    fderiv ℝ (fun q => ((u q).2 : ℂ)) p (0, 1) = _
  rw [fderiv_complexify (hu.fst.differentiable (by simp) p),
    fderiv_complexify (hu.snd.differentiable (by simp) p)]
  simp only [PhysicalStress.divergence, PhysicalStress.directional, Complex.ofReal_add]

theorem ofPeriodicPlanar_hasZeroDivergence (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    HasZeroDivergence (SobolevLens.ofPeriodicPlanar u hu hp) := by
  intro p
  change pullback (divergenceScalar (SobolevLens.ofPeriodicPlanar u hu hp)).val p = 0
  rw [ofPeriodicPlanar_divergence, hdiv, Complex.ofReal_zero]

theorem leray_ofPeriodicPlanar_of_divergence_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    leray (vectorL2 (SobolevLens.ofPeriodicPlanar u hu hp)) =
      vectorL2 (SobolevLens.ofPeriodicPlanar u hu hp) :=
  leray_vectorL2_of_divergence_zero _ (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv)

theorem projection_ofPeriodicPlanar_of_divergence_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    projection (m : ℝ) (ofSmoothVector m (SobolevLens.ofPeriodicPlanar u hu hp)) =
      ofSmoothVector m (SobolevLens.ofPeriodicPlanar u hu hp) :=
  projection_ofSmoothVector_of_divergence_zero m _
    (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv)

/-- The actual real planar directional derivative of a vector field. -/
def planarDirectional (u : Plane → Plane) (d : Plane) : Plane → Plane :=
  fun p => fderiv ℝ u p d

theorem planarDirectional_contDiff (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (d : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (planarDirectional u d) :=
  (ContinuousLinearMap.apply ℝ Plane d).contDiff.comp (hu.fderiv_right (by simp))

theorem planarDirectional_periodic (u : Plane → Plane)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (d p : Plane)
    (n : Periodization.Lattice) :
    planarDirectional u d (p + Periodization.shift 1 n) = planarDirectional u d p := by
  unfold planarDirectional
  rw [← fderiv_comp_add_right]
  congr 2
  exact funext (fun q => hp q n)

/-- The quotient directional derivative is precisely the complexification
of the actual planar derivative, inside the canonical smooth field type. -/
theorem vectorDirectional_ofPeriodicPlanar (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (d : Plane) :
    vectorDirectional (SobolevLens.ofPeriodicPlanar u hu hp) d =
      SobolevLens.ofPeriodicPlanar (planarDirectional u d)
        (planarDirectional_contDiff u hu d) (planarDirectional_periodic u hp d) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change fderiv ℝ (fun q => ((u q).1 : ℂ)) p d = ((fderiv ℝ u p d).1 : ℂ)
    rw [fderiv_complexify (hu.fst.differentiable (by simp) p),
      fderiv.fst (hu.differentiable (by simp) p)]
    rfl
  · change fderiv ℝ (fun q => ((u q).2 : ℂ)) p d = ((fderiv ℝ u p d).2 : ℂ)
    rw [fderiv_complexify (hu.snd.differentiable (by simp) p),
      fderiv.snd (hu.differentiable (by simp) p)]
    rfl

/-- Actual H^m projection identity for the physical directional derivative
of a smooth solenoidal periodic planar field. -/
theorem projection_planarDirectional_of_divergence_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) (d : Plane) :
    projection (m : ℝ) (ofSmoothVector m
      (SobolevLens.ofPeriodicPlanar (planarDirectional u d)
        (planarDirectional_contDiff u hu d) (planarDirectional_periodic u hp d))) =
      ofSmoothVector m (SobolevLens.ofPeriodicPlanar (planarDirectional u d)
        (planarDirectional_contDiff u hu d) (planarDirectional_periodic u hp d)) := by
  rw [← vectorDirectional_ofPeriodicPlanar]
  exact projection_directionalSobolev m _ (ofPeriodicPlanar_hasZeroDivergence u hu hp hdiv) d

end FlowAnalysis.TorusSolenoidal
