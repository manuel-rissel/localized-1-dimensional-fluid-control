module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusDerivatives

@[expose] public section

/-!
# Actual smooth vector fields and tensor divergence on the torus

The vector fields are formed from genuine continuous scalar functions, and
their L² representatives use the actual torus embedding.  Tensor divergence
is constructed from actual coordinate derivatives before applying Fourier
analysis or the actual Leray projection.
-/

noncomputable section

open MeasureTheory

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace FlowAnalysis.TorusSmooth

open TorusFourier FourierLeray Concentration

def add (f g : SmoothScalar) : SmoothScalar :=
  ⟨f.val + g.val, f.property.add g.property⟩

def sub (f g : SmoothScalar) : SmoothScalar :=
  ⟨f.val - g.val, f.property.sub g.property⟩

def neg (f : SmoothScalar) : SmoothScalar := ⟨-f.val, f.property.neg⟩

def smul (c : ℂ) (f : SmoothScalar) : SmoothScalar :=
  ⟨c • f.val, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun p => c • pullback f.val p)
    exact f.property.const_smul c⟩

@[simp] theorem add_val (f g : SmoothScalar) : (add f g).val = f.val + g.val := rfl
@[simp] theorem sub_val (f g : SmoothScalar) : (sub f g).val = f.val - g.val := rfl
@[simp] theorem neg_val (f : SmoothScalar) : (neg f).val = -f.val := rfl
@[simp] theorem smul_val (c : ℂ) (f : SmoothScalar) : (smul c f).val = c • f.val := rfl

abbrev SmoothVector := Fin 2 → SmoothScalar

def vectorContinuous (u : SmoothVector) : C(Torus, Coefficient) where
  toFun q := WithLp.toLp 2 (fun i => (u i).val q)
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi (fun i => (u i).val.continuous))

@[simp] theorem vectorContinuous_apply (u : SmoothVector) (q : Torus) (i : Fin 2) :
    vectorContinuous u q i = (u i).val q := rfl

def vectorL2 (u : SmoothVector) : TorusL2 := TorusFourier.ofContinuous (vectorContinuous u)

def vectorDerivativeWord (u : SmoothVector) (js : List (Fin 2)) : SmoothVector :=
  fun i => derivativeWord (u i) js

def vectorAdd (u v : SmoothVector) : SmoothVector := fun i => add (u i) (v i)
def vectorSub (u v : SmoothVector) : SmoothVector := fun i => sub (u i) (v i)

@[simp] theorem vectorL2_add (u v : SmoothVector) :
    vectorL2 (vectorAdd u v) = vectorL2 u + vectorL2 v := by
  apply PiLp.ext
  intro i
  change (ContinuousMap.toLp 2 volume ℂ) ((u i).val + (v i).val) =
    (ContinuousMap.toLp 2 volume ℂ) (u i).val + (ContinuousMap.toLp 2 volume ℂ) (v i).val
  exact map_add _ _ _

@[simp] theorem vectorL2_sub (u v : SmoothVector) :
    vectorL2 (vectorSub u v) = vectorL2 u - vectorL2 v := by
  apply PiLp.ext
  intro i
  change (ContinuousMap.toLp 2 volume ℂ) ((u i).val - (v i).val) =
    (ContinuousMap.toLp 2 volume ℂ) (u i).val - (ContinuousMap.toLp 2 volume ℂ) (v i).val
  exact map_sub _ _ _

theorem vectorL2_fourier_component (u : SmoothVector) (k : Frequency) (i : Fin 2) :
    TorusFourier.fourier (vectorL2 u) k i = UnitAddTorus.mFourierCoeff (u i).val k := by
  rw [vectorL2, TorusFourier.ofContinuous_fourier]
  rfl

theorem vectorL2_derivativeWord_fourier (u : SmoothVector) (js : List (Fin 2))
    (k : Frequency) (i : Fin 2) :
    TorusFourier.fourier (vectorL2 (vectorDerivativeWord u js)) k i =
      (js.map (TorusDerivatives.symbol k)).prod * TorusFourier.fourier (vectorL2 u) k i := by
  rw [vectorL2_fourier_component, vectorL2_fourier_component]
  exact TorusDerivatives.mFourierCoeff_derivativeWord (u i) js k

end FlowAnalysis.TorusSmooth

namespace FlowAnalysis.TorusDerivatives

open TorusFourier FourierLeray

theorem mFourierCoeff_add (f g : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
  simp only [UnitAddTorus.mFourierCoeff, ContinuousMap.add_apply, smul_eq_mul, mul_add]
  exact integral_add
    (((UnitAddTorus.mFourier (-k)).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((UnitAddTorus.mFourier (-k)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem mFourierCoeff_sub (f g : C(Torus, ℂ)) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (f - g) k =
      UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff g k := by
  simp only [UnitAddTorus.mFourierCoeff, ContinuousMap.sub_apply, smul_eq_mul, mul_sub]
  exact integral_sub
    (((UnitAddTorus.mFourier (-k)).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((UnitAddTorus.mFourier (-k)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

end FlowAnalysis.TorusDerivatives

namespace FlowAnalysis.TorusTensorDerivatives

open TorusFourier FourierLeray TorusSmooth TorusDerivatives

abbrev SmoothTensor := Fin 2 → Fin 2 → SmoothScalar

/-- Row divergence, formed from the actual coordinate derivatives. -/
def divergence (S : SmoothTensor) : SmoothVector :=
  fun i => TorusSmooth.add (derivative (S i 0) 0) (derivative (S i 1) 1)

theorem divergence_pullback (S : SmoothTensor) (i : Fin 2) (p : TorusSmooth.Plane) :
    pullback (divergence S i).val p =
      fderiv ℝ (pullback (S i 0).val) p (1, 0) +
        fderiv ℝ (pullback (S i 1).val) p (0, 1) := rfl

def divergenceL2 (S : SmoothTensor) : TorusL2 := vectorL2 (divergence S)

/-- The displayed coefficient is derived from physical differentiation. -/
def divergenceCoefficient (S : SmoothTensor) (k : Frequency) : Coefficient :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2,
    symbol k j * UnitAddTorus.mFourierCoeff (S i j).val k)

theorem divergence_fourier_component (S : SmoothTensor) (k : Frequency) (i : Fin 2) :
    TorusFourier.fourier (divergenceL2 S) k i =
      symbol k 0 * UnitAddTorus.mFourierCoeff (S i 0).val k +
        symbol k 1 * UnitAddTorus.mFourierCoeff (S i 1).val k := by
  rw [divergenceL2, vectorL2_fourier_component]
  change UnitAddTorus.mFourierCoeff
    ((derivative (S i 0) 0).val + (derivative (S i 1) 1).val) k = _
  rw [mFourierCoeff_add, mFourierCoeff_derivative, mFourierCoeff_derivative]

theorem divergence_fourier (S : SmoothTensor) (k : Frequency) :
    TorusFourier.fourier (divergenceL2 S) k = divergenceCoefficient S k := by
  ext i
  simpa [divergenceCoefficient, Fin.sum_univ_two] using divergence_fourier_component S k i

theorem divergence_mean_zero (S : SmoothTensor) : mean (divergenceL2 S) = 0 := by
  rw [← fourier_zero_eq_mean, divergence_fourier]
  ext i
  simp [divergenceCoefficient]

/-- The actual Leray projection acts after the actual physical divergence. -/
def projectedDivergence (S : SmoothTensor) : TorusL2 := leray (divergenceL2 S)

theorem projectedDivergence_fourier (S : SmoothTensor) (k : Frequency) :
    TorusFourier.fourier (projectedDivergence S) k =
      multiplier k (divergenceCoefficient S k) := by
  rw [projectedDivergence, leray_coefficient, divergence_fourier]

theorem projectedDivergence_fourier_component (S : SmoothTensor) (k : Frequency) (i : Fin 2) :
    TorusFourier.fourier (projectedDivergence S) k i =
      divergenceCoefficient S k i -
        (frequencyDivergence k (divergenceCoefficient S k) / (squaredFrequency k : ℂ)) *
          (k i : ℂ) := by
  rw [projectedDivergence_fourier, multiplier_coordinate_formula]

theorem projectedDivergence_mean_zero (S : SmoothTensor) :
    mean (projectedDivergence S) = 0 := by
  rw [projectedDivergence, leray_preserves_mean, divergence_mean_zero]

theorem projectedDivergence_frequencyDivergence (S : SmoothTensor) (k : Frequency) :
    frequencyDivergence k (TorusFourier.fourier (projectedDivergence S) k) = 0 :=
  leray_divergence (divergenceL2 S) k

theorem projectedDivergence_leray (S : SmoothTensor) :
    leray (projectedDivergence S) = projectedDivergence S :=
  leray_idempotent (divergenceL2 S)

theorem projectedDivergence_norm_le (S : SmoothTensor) :
    ‖projectedDivergence S‖ ≤ ‖divergenceL2 S‖ :=
  leray_norm_le (divergenceL2 S)

end FlowAnalysis.TorusTensorDerivatives
