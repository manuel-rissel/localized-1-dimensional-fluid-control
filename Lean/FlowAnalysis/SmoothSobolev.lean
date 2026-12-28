module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierSobolevEnergy
public import FlowAnalysis.TorusTensorDerivatives

@[expose] public section

/-!
# Actual smooth periodic derivatives and Fourier Sobolev convergence

Smooth vector fields are actual pairs of smooth functions on the quotient
torus.  Their derivatives are the descended planar Fréchet derivatives.
The integral Fourier coefficient identities and the finite-energy estimate
construct their genuine Fourier Sobolev representatives.  The cell-energy
formulas below use normalized Haar measure and ordinary Lebesgue measure
on the unit square, with the normalization proved in `TorusIntegration`.
-/

noncomputable section

namespace FlowAnalysis.SmoothSobolev

open Set Filter MeasureTheory
open FourierLeray TorusFourier TorusSobolev TorusSmooth FourierSobolevEnergy
open PeriodicSobolev Concentration
open scoped ENNReal Topology

def coordinateIndices (m : ℕ) (a : MultiIndex m) : List (Fin 2) :=
  List.replicate a.val.1.val 0 ++ List.replicate a.val.2.val 1

theorem coordinateIndices_map (m : ℕ) (a : MultiIndex m) :
    (coordinateIndices m a).map DistributionAffine2D.coordinateDirection =
      coordinateWord m a := by
  simp [coordinateIndices, coordinateWord, DistributionAffine2D.coordinateDirection]

/-- A family of genuine torus L² fields obtained by actual differentiation. -/
def derivativeField (m : ℕ) (f : SmoothVector) (a : MultiIndex m) : TorusL2 :=
  vectorL2 (vectorDerivativeWord f (coordinateIndices m a))

@[simp] theorem derivativeField_zero (m : ℕ) (f : SmoothVector) :
    derivativeField m f (zeroIndex m) = vectorL2 f := rfl

theorem derivativeField_fourier (m : ℕ) (f : SmoothVector) (a : MultiIndex m)
    (k : Frequency) :
    fourier (derivativeField m f a) k = multiSymbol m k a • fourier (vectorL2 f) k := by
  apply PiLp.ext
  intro i
  change fourier (vectorL2 (vectorDerivativeWord f (coordinateIndices m a))) k i =
    multiSymbol m k a * fourier (vectorL2 f) k i
  rw [vectorL2_fourier_component, vectorL2_fourier_component]
  exact TorusDerivatives.mFourierCoeff_derivativeWord_coordinates
    (f i) a.val.1.val a.val.2.val k

theorem vectorL2_hasOrder (m : ℕ) (f : SmoothVector) : HasOrder (m : ℝ) (vectorL2 f) := by
  apply hasOrder_of_pure_derivatives m _
    (derivativeField m f (firstIndex m)) (derivativeField m f (secondIndex m))
  · intro k
    simpa only [multiSymbol_first] using derivativeField_fourier m f (firstIndex m) k
  · intro k
    simpa only [multiSymbol_second] using derivativeField_fourier m f (secondIndex m) k

/-- The Fourier Sobolev element is constructed from actual smooth functions;
neither membership nor a derivative multiplier identity is assumed. -/
def ofSmoothVector (m : ℕ) (f : SmoothVector) : Sobolev (m : ℝ) :=
  ⟨vectorL2 f, vectorL2_hasOrder m f⟩

@[simp] theorem ofSmoothVector_underlying (m : ℕ) (f : SmoothVector) :
    (ofSmoothVector m f).1 = vectorL2 f := rfl

theorem norm_sq_le_derivative_energy (m : ℕ) (f : SmoothVector) :
    ‖ofSmoothVector m f‖ ^ 2 ≤ 3 ^ (m + 1) * derivativeEnergy m (derivativeField m f) := by
  have hc : ∀ a k, fourier (derivativeField m f a) k =
      multiSymbol m k a • fourier (derivativeField m f (zeroIndex m)) k := by
    simpa only [derivativeField_zero] using derivativeField_fourier m f
  have heq : ofSmoothVector m f = ofDerivativeFamily m (derivativeField m f) hc := rfl
  rw [heq]
  exact norm_sq_le_derivative_family m _ hc

theorem derivativeField_sub_fourier (m : ℕ) (f g : SmoothVector) (a : MultiIndex m)
    (k : Frequency) :
    fourier (derivativeField m f a - derivativeField m g a) k =
      multiSymbol m k a • fourier (vectorL2 f - vectorL2 g) k := by
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, derivativeField_fourier, smul_sub]

theorem norm_sq_sub_le_derivative_energy (m : ℕ) (f g : SmoothVector) :
    ‖ofSmoothVector m f - ofSmoothVector m g‖ ^ 2 ≤
      3 ^ (m + 1) * derivativeEnergy m (fun a => derivativeField m f a - derivativeField m g a) := by
  have hc : ∀ a k, fourier (derivativeField m f a - derivativeField m g a) k =
      multiSymbol m k a • fourier
        (derivativeField m f (zeroIndex m) - derivativeField m g (zeroIndex m)) k := by
    simpa only [derivativeField_zero] using derivativeField_sub_fourier m f g
  have heq : ofSmoothVector m f - ofSmoothVector m g =
      ofDerivativeFamily m (fun a => derivativeField m f a - derivativeField m g a) hc := rfl
  rw [heq]
  exact norm_sq_le_derivative_family m _ hc

/-- The actual finite physical energy over the unit square.  The inner finite
sum is the Euclidean vector norm squared, expressed componentwise. -/
def cellDerivativeEnergy (m : ℕ) (f g : SmoothVector) : ℝ :=
  ∑ a : MultiIndex m, ∫ p in Periodization.cell 1, ∑ i : Fin 2,
    ‖directionalWord (coordinateWord m a) (pullback (f i).val) p -
      directionalWord (coordinateWord m a) (pullback (g i).val) p‖ ^ 2

theorem vectorL2_sub_norm_sq_eq_cell (f g : SmoothVector) :
    ‖vectorL2 f - vectorL2 g‖ ^ 2 =
      ∫ p in Periodization.cell 1, ∑ i : Fin 2,
        ‖pullback (f i).val p - pullback (g i).val p‖ ^ 2 := by
  have heq : vectorL2 f - vectorL2 g = ofContinuous (vectorContinuous f - vectorContinuous g) :=
    (LocalTorusForcing.ofContinuousLinearMap.map_sub (vectorContinuous f) (vectorContinuous g)).symm
  rw [heq, TorusIntegration.ofContinuous_norm_sq_eq_cell _ 0 0]
  simp only [zero_add, Periodization.cell, PiLp.norm_sq_eq_of_L2]
  rfl

theorem derivative_energy_eq_cell (m : ℕ) (f g : SmoothVector) :
    derivativeEnergy m (fun a => derivativeField m f a - derivativeField m g a) =
      cellDerivativeEnergy m f g := by
  unfold derivativeEnergy cellDerivativeEnergy
  apply Finset.sum_congr rfl
  intro a ha
  simp only [derivativeField, vectorL2_sub_norm_sq_eq_cell,
    vectorDerivativeWord, derivativeWord_pullback, coordinateIndices_map]

/-- The function-space Sobolev norm is bounded by Lebesgue integrals of the
actual derivatives; every Fourier/physical identification has been proved. -/
theorem norm_sq_sub_le_cell_energy (m : ℕ) (f g : SmoothVector) :
    ‖ofSmoothVector m f - ofSmoothVector m g‖ ^ 2 ≤
      3 ^ (m + 1) * cellDerivativeEnergy m f g := by
  simpa only [derivative_energy_eq_cell] using norm_sq_sub_le_derivative_energy m f g

/-- Uniform convergence of continuous functions implies convergence of their
actual squared L² error on the unit square.  The target may be any normed
additive group, in particular the complex scalar fields used above. -/
theorem tendsto_cell_sq_error {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {l : Filter ι} {F : ι → (ℝ × ℝ) → E} {f : (ℝ × ℝ) → E}
    (hF : ∀ t, Continuous (F t)) (hf : Continuous f)
    (hlim : TendstoUniformly F f l) :
    Tendsto (fun t => ∫ p in Periodization.cell 1, ‖F t p - f p‖ ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim δ hδ] with t ht
  have hb : ∀ p, ‖F t p - f p‖ ≤ δ := by
    intro p
    simpa only [dist_eq_norm, norm_sub_rev] using (ht p).le
  have hint : IntegrableOn (fun p => ‖F t p - f p‖ ^ 2) (Periodization.cell 1) :=
    (((hF t).sub hf).norm.pow 2).continuousOn.integrableOn_compact (Periodization.isCompact_cell 1)
  have hbound : (∫ p in Periodization.cell 1, ‖F t p - f p‖ ^ 2) ≤ δ ^ 2 := by
    calc
      _ ≤ ∫ _p in Periodization.cell 1, δ ^ 2 :=
        setIntegral_mono_on hint
          (continuous_const.continuousOn.integrableOn_compact (Periodization.isCompact_cell 1))
          (Periodization.isCompact_cell 1).measurableSet
          (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hb p) 2)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, PeriodicSobolev.cell_volume_real zero_lt_one]
        norm_num
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  nlinarith

theorem cellDerivativeEnergy_eq_sum (m : ℕ) (f g : SmoothVector) :
    cellDerivativeEnergy m f g = ∑ a : MultiIndex m, ∑ i : Fin 2,
      ∫ p in Periodization.cell 1,
        ‖directionalWord (coordinateWord m a) (pullback (f i).val) p -
          directionalWord (coordinateWord m a) (pullback (g i).val) p‖ ^ 2 := by
  unfold cellDerivativeEnergy
  apply Finset.sum_congr rfl
  intro a ha
  apply integral_finsetSum
  intro i hi
  exact (((contDiff_directionalWord (f i).property (coordinateWord m a)).continuous.sub
    (contDiff_directionalWord (g i).property (coordinateWord m a)).continuous).norm.pow 2).continuousOn.integrableOn_compact
      (Periodization.isCompact_cell 1)

/-- Only the finitely many coordinate derivatives through order `m` are
needed to make the actual physical derivative energy tend to zero. -/
theorem tendsto_cellDerivativeEnergy (m : ℕ) {ι : Type*} {l : Filter ι}
    (F : ι → SmoothVector) (f : SmoothVector)
    (hlim : ∀ a : MultiIndex m, ∀ i : Fin 2,
      TendstoUniformly (fun t => directionalWord (coordinateWord m a) (pullback (F t i).val))
        (directionalWord (coordinateWord m a) (pullback (f i).val)) l) :
    Tendsto (fun t => cellDerivativeEnergy m (F t) f) l (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_cell_sq_error
        (fun t => (contDiff_directionalWord (F t i).property (coordinateWord m a)).continuous)
        (contDiff_directionalWord (f i).property (coordinateWord m a)).continuous (hlim a i)))
  simpa only [← cellDerivativeEnergy_eq_sum, Finset.sum_const_zero] using h

/-- Physical finite derivative-energy convergence implies convergence in the
norm topology of the actual Fourier Sobolev function space. -/
theorem tendsto_ofSmoothVector_of_cell_energy (m : ℕ) {ι : Type*} {l : Filter ι}
    (F : ι → SmoothVector) (f : SmoothVector)
    (henergy : Tendsto (fun t => cellDerivativeEnergy m (F t) f) l (𝓝 0)) :
    Tendsto (fun t => ofSmoothVector m (F t)) l (𝓝 (ofSmoothVector m f)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm (fun t => Real.le_sqrt_of_sq_le
    (norm_sq_sub_le_cell_energy m (F t) f))
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
      (show Tendsto (fun t => 3 ^ (m + 1) * cellDerivativeEnergy m (F t) f) l (𝓝 0) by
        simpa using henergy.const_mul (3 ^ (m + 1)))

theorem tendsto_ofSmoothVector_of_coordinate_derivatives (m : ℕ)
    {ι : Type*} {l : Filter ι} (F : ι → SmoothVector) (f : SmoothVector)
    (hlim : ∀ a : MultiIndex m, ∀ i : Fin 2,
      TendstoUniformly (fun t => directionalWord (coordinateWord m a) (pullback (F t i).val))
        (directionalWord (coordinateWord m a) (pullback (f i).val)) l) :
    Tendsto (fun t => ofSmoothVector m (F t)) l (𝓝 (ofSmoothVector m f)) :=
  tendsto_ofSmoothVector_of_cell_energy m F f (tendsto_cellDerivativeEnergy m F f hlim)

/-- A convenient interface for existing all-word concentration theorems.
This conclusion is convergence of actual quotient-torus functions in `H^m`. -/
theorem tendsto_ofSmoothVector_of_all_derivatives (m : ℕ)
    {ι : Type*} {l : Filter ι} (F : ι → SmoothVector) (f : SmoothVector)
    (hlim : ∀ i : Fin 2, ∀ vs : List (ℝ × ℝ),
      TendstoUniformly (fun t => directionalWord vs (pullback (F t i).val))
        (directionalWord vs (pullback (f i).val)) l) :
    Tendsto (fun t => ofSmoothVector m (F t)) l (𝓝 (ofSmoothVector m f)) :=
  tendsto_ofSmoothVector_of_coordinate_derivatives m F f (fun a i => hlim i (coordinateWord m a))

/-- Smooth real planar periodic components, descended and complexified in the
actual quotient function space. -/
def ofRealPeriodicVector (f : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hp : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p) : SmoothVector :=
  fun i => ofRealPeriodic (f i) (hf i) (hp i)

@[simp] theorem ofRealPeriodicVector_pullback (f : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hp : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p) (i : Fin 2) :
    pullback (ofRealPeriodicVector f hf hp i).val = fun p => (f i p : ℂ) := rfl

theorem directionalWord_ofRealPeriodicVector (f : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hp : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p)
    (i : Fin 2) (vs : List (ℝ × ℝ)) :
    directionalWord vs (pullback (ofRealPeriodicVector f hf hp i).val) =
      fun p => ((directionalWord vs (f i) p : ℝ) : ℂ) := by
  rw [ofRealPeriodicVector_pullback]
  simpa only [Complex.real_smul, mul_one] using directionalWord_smul_const (hf i) (1 : ℂ) vs

/-- For real components this is exactly the defined finite-order
physical Sobolev derivative energy, summed over the two velocity components. -/
theorem cellDerivativeEnergy_real (m : ℕ) (f g : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hpf : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p)
    (hpg : ∀ i p n, g i (p + Periodization.shift 1 n) = g i p) :
    cellDerivativeEnergy m (ofRealPeriodicVector f hf hpf) (ofRealPeriodicVector g hg hpg) =
      ∑ i : Fin 2, sobolevDerivativeEnergy m 1 (f i) (g i) := by
  rw [cellDerivativeEnergy_eq_sum, Finset.sum_comm]
  simp only [directionalWord_ofRealPeriodicVector, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sobolevDerivativeEnergy, finiteDerivativeEnergy]

theorem norm_sq_sub_le_real_derivative_energy (m : ℕ) (f g : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hpf : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p)
    (hpg : ∀ i p n, g i (p + Periodization.shift 1 n) = g i p) :
    ‖ofSmoothVector m (ofRealPeriodicVector f hf hpf) -
      ofSmoothVector m (ofRealPeriodicVector g hg hpg)‖ ^ 2 ≤
        3 ^ (m + 1) * ∑ i : Fin 2, sobolevDerivativeEnergy m 1 (f i) (g i) := by
  simpa only [cellDerivativeEnergy_real] using norm_sq_sub_le_cell_energy m
    (ofRealPeriodicVector f hf hpf) (ofRealPeriodicVector g hg hpg)

/-- A direct bridge from the real, physical all-word concentration statements
to the genuine integer-order Sobolev topology of quotient-torus functions. -/
theorem tendsto_ofRealPeriodicVector (m : ℕ) {ι : Type*} {l : Filter ι}
    (F : ι → Fin 2 → (ℝ × ℝ) → ℝ) (f : Fin 2 → (ℝ × ℝ) → ℝ)
    (hF : ∀ t i, ContDiff ℝ (⊤ : ℕ∞) (F t i))
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hPF : ∀ t i p n, F t i (p + Periodization.shift 1 n) = F t i p)
    (hpf : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p)
    (hlim : ∀ i : Fin 2, ∀ vs : List (ℝ × ℝ),
      TendstoUniformly (fun t => directionalWord vs (F t i)) (directionalWord vs (f i)) l) :
    Tendsto (fun t => ofSmoothVector m (ofRealPeriodicVector (F t) (hF t) (hPF t))) l
      (𝓝 (ofSmoothVector m (ofRealPeriodicVector f hf hpf))) := by
  apply tendsto_ofSmoothVector_of_all_derivatives
  intro i vs
  simp only [directionalWord_ofRealPeriodicVector]
  exact Complex.ofRealCLM.uniformContinuous.comp_tendstoUniformly (hlim i vs)

end FlowAnalysis.SmoothSobolev
