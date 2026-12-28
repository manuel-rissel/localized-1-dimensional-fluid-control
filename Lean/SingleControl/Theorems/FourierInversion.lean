module
public import Planar.FourierControlCriterion
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Central inversion on the periodic Sobolev space

Pullback by x ↦ −x reverses the Fourier index. Conjugating this permutation
by the weighted Fourier isometry gives the action on every integer order.
The action commutes with the Leray projection because its symbol is even.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

namespace HalfTurn
open FourierLeray TorusFourier TorusSobolev
open PhysicalTranslation (weightedEquiv)
open LocalTorusForcing (toTorus)
open SmoothFourierSynthesis (coefficientCLM_apply)

/-- Spatial pullback. The sign for transforming velocities is added separately. -/
def pull : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨fun p => v.val (-p), (smooth v).comp contDiff_id.neg, by
    intro p n
    change v.val (-(p + Periodization.shift 1 n)) = _
    rw [show -(p + Periodization.shift 1 n) = -p + Periodization.shift 1 (-n) by
      simp [Periodization.shift,add_comm]]
    exact periodic v _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (v : SmoothField) (p : ℝ × ℝ) : (pull v).val p = v.val (-p) := rfl

private theorem component_pull (v : SmoothField) (i : Fin 2) (q : Torus) :
    component (pull v) i q = component v i (-q) := by
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hz : toTorus (0 : ℝ × ℝ) = 0 := by
    ext j
    fin_cases j <;> rfl
  have hn : toTorus (-p) = -toTorus p := by
    simpa only [zero_sub,hz] using TorusConvolution.toTorus_sub 0 p
  rw [← hn,component_apply,component_apply,pull_apply]

private theorem character_neg (j : Frequency) (q : Torus) :
    UnitAddTorus.mFourier j (-q) = UnitAddTorus.mFourier (-j) q := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Pi.neg_apply,
    _root_.fourier_apply,smul_neg,neg_smul]

section Haar
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance : Measure.IsNegInvariant (volume : Measure Torus) :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume

theorem pull_fourier (m : ℕ) (v : SmoothField) (j : Frequency) :
    fourier (realize m (pull v)).val j = fourier (realize m v).val (-j) := by
  ext i
  rw [component_coeff,component_coeff,coefficientCLM_apply,coefficientCLM_apply,
    UnitAddTorus.mFourierCoeff,UnitAddTorus.mFourierCoeff]
  rw [← integral_neg_eq_self (fun q : Torus => UnitAddTorus.mFourier (-j) q •
    component (pull v) i q) volume]
  simp only [component_pull,character_neg,neg_neg]

end Haar

def permute : FourierL2 →ₗ[ℂ] FourierL2 where
  toFun u := ⟨fun j => u (-j),by
    apply memℓp_gen
    exact ((lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
      (show Function.Injective (fun k : Frequency => -k) from neg_injective)⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

def permutation : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toLinearMap := permute
  norm_map' u := by
    have he : ‖permute u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [FourierTranspose.norm_sq_eq_tsum,FourierTranspose.norm_sq_eq_tsum]
      exact (Equiv.neg Frequency).tsum_eq (fun j : Frequency => ‖u j‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def reflect (m : ℕ) : Sobolev (m:ℝ) →ₗᵢ[ℂ] Sobolev (m:ℝ) :=
  (weightedEquiv m).symm.toLinearIsometry.comp
    (permutation.comp (weightedEquiv m).toLinearIsometry)

theorem reflect_fourier (m : ℕ) (u : Sobolev (m:ℝ)) (j : Frequency) :
    fourier (reflect m u).val j = fourier u.val (-j) := by
  have he : weighted (m:ℝ) (reflect m u) = permute (weighted (m:ℝ) u) :=
    (weightedEquiv m).apply_symm_apply (permutation (weightedEquiv m u))
  have h := congrArg (fun z : FourierL2 => z j) he
  change (sobolevWeight (m:ℝ) j : ℂ) • fourier (reflect m u).val j =
    (sobolevWeight (m:ℝ) (-j) : ℂ) • fourier u.val (-j) at h
  rw [RealSolenoidalRetraction.sobolevWeight_neg] at h
  exact smul_right_injective _ (by exact_mod_cast (sobolevWeight_pos (m:ℝ) j).ne' :
    (sobolevWeight (m:ℝ) j : ℂ) ≠ 0) h

theorem reflect_realize (m : ℕ) (v : SmoothField) :
    reflect m (realize m v) = realize m (pull v) := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext j
  rw [reflect_fourier,pull_fourier]

private theorem multiplier_neg (j : Frequency) (v : Coefficient) :
    multiplier (-j) v = multiplier j v := by
  have h : frequencyDivergence (-j) v = -frequencyDivergence j v := by
    simp [frequencyDivergence]
  ext i
  simp only [multiplier_coordinate_formula,h,TorusReal.squaredFrequency_neg,
    Pi.neg_apply,Int.cast_neg,neg_div,neg_mul_neg]

theorem reflect_projection (m : ℕ) (u : Sobolev (m:ℝ)) :
    reflect m (projection (m:ℝ) u) = projection (m:ℝ) (reflect m u) := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext j
  rw [reflect_fourier,projection_underlying,projection_underlying,leray_coefficient,
    leray_coefficient,reflect_fourier,multiplier_neg]

end HalfTurn
end SingleControl.Theorems
