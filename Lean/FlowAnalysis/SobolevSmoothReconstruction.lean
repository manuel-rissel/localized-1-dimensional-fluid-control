module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.BoundedDerivative
public import FlowAnalysis.PeriodicInverseLaplacian
public import FlowAnalysis.TorusReal

@[expose] public section

/-!
# Actual smooth representatives from membership in every Sobolev order

The input is an actual torus L2 equivalence class with finite Sobolev norm
at every natural order. No smooth representative is assumed. Each coordinate
word derivative is first placed in H2 by a proved Fourier weight estimate.
Absolute summability of its Fourier coefficients then gives the rapid
summability condition needed by the actual smooth Fourier synthesis theorem.
Fourier uniqueness identifies the synthesized smooth field with the original
L2 class. Real-valued classes are reconstructed by real smooth periodic planar
fields, with exact equality in every Sobolev order.
-/

noncomputable section

namespace FlowAnalysis.SobolevSmoothReconstruction

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevScale TorusDerivatives BoundedDerivative
open SmoothFourierSynthesis PeriodicInverseLaplacian SobolevLens CoreTransportSobolev
open scoped ENNReal Topology ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- Every coordinate word consumes exactly its length in the Fourier weight. -/
theorem derivative_weighted_norm_le (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) (k : Frequency) :
    ‖(sobolevWeight (m : ℝ) k : ℂ) •
      fourier (wordDerivative (m + js.length) js (by omega) u) k‖ ≤
      (2 * Real.pi) ^ js.length * ‖weighted ((m + js.length : ℕ) : ℝ) u k‖ := by
  rw [weighted_coefficient_norm, wordDerivative_fourier, norm_smul,
    weighted_apply, weighted_coefficient_norm]
  calc
    _ ≤ sobolevWeight (m : ℝ) k *
        (((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) *
          ‖fourier u.val k‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (wordSymbol_norm_le k js) (norm_nonneg _))
        (sobolevWeight_pos _ _).le
    _ = _ := by
      have hw : sobolevWeight ((m + js.length : ℕ) : ℝ) k =
          sobolevWeight (m : ℝ) k * sobolevWeight (js.length : ℝ) k := by
        rw [Nat.cast_add, sobolevWeight_add]
      rw [hw]
      ring

/-- The actual inverse-Fourier derivative is in Hm when its input is in
H^(m+length). The statement applies to nonsmooth Sobolev input. -/
theorem derivative_hasOrder (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) :
    HasOrder (m : ℝ) (wordDerivative (m + js.length) js (by omega) u) := by
  let v : FourierL2 := ((2 * Real.pi) ^ js.length) • weighted ((m + js.length : ℕ) : ℝ) u
  have hv (k : Frequency) :
      ‖(sobolevWeight (m : ℝ) k : ℂ) •
        fourier (wordDerivative (m + js.length) js (by omega) u) k‖ ≤ ‖v k‖ := by
    change _ ≤ ‖((2 * Real.pi) ^ js.length : ℝ) • weighted ((m + js.length : ℕ) : ℝ) u k‖
    rw [norm_smul ((2 * Real.pi) ^ js.length : ℝ) (weighted ((m + js.length : ℕ) : ℝ) u k),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ js.length)]
    exact derivative_weighted_norm_le m js u k
  apply memℓp_gen
  exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => Real.rpow_le_rpow (norm_nonneg _) (hv k) (by norm_num))
    ((lp.memℓp v).summable (by norm_num))

/-- A Sobolev realization of the actual derivative in its lower-order space. -/
def derivativeSobolev (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) : Sobolev (m : ℝ) :=
  ⟨wordDerivative (m + js.length) js (by omega) u, derivative_hasOrder m js u⟩

theorem derivativeSobolev_fourier (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) (k : Frequency) :
    fourier (derivativeSobolev m js u).val k =
      (js.map (symbol k)).prod • fourier u.val k :=
  wordDerivative_fourier (m + js.length) js (by omega) u k

/-- The derivative-loss estimate has the explicit unit-period Fourier constant. -/
theorem derivativeSobolev_norm_le (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) :
    ‖derivativeSobolev m js u‖ ≤ (2 * Real.pi) ^ js.length * ‖u‖ := by
  apply norm_le_of_multiplier _ _ (fun k => (js.map (symbol k)).prod) (by positivity)
  · exact derivativeSobolev_fourier m js u
  · intro k
    calc
      _ ≤ sobolevWeight (m : ℝ) k *
          ((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) :=
        mul_le_mul_of_nonneg_left (wordSymbol_norm_le k js) (sobolevWeight_pos _ _).le
      _ = _ := by
        have hw : sobolevWeight ((m + js.length : ℕ) : ℝ) k =
            sobolevWeight (m : ℝ) k * sobolevWeight (js.length : ℝ) k := by
          rw [Nat.cast_add, sobolevWeight_add]
        rw [hw]
        ring

/-- The derivative realization is linear as a map between its actual source
and target Sobolev spaces. -/
def derivativeLinear (m : ℕ) (js : List (Fin 2)) :
    Sobolev ((m + js.length : ℕ) : ℝ) →ₗ[ℂ] Sobolev (m : ℝ) where
  toFun := derivativeSobolev m js
  map_add' u v := by
    apply Subtype.ext
    exact (wordDerivative (m + js.length) js (by omega)).map_add u v
  map_smul' c u := by
    apply Subtype.ext
    exact (wordDerivative (m + js.length) js (by omega)).map_smul c u

/-- The bounded spatial derivative between the genuine Sobolev orders. -/
def derivativeMap (m : ℕ) (js : List (Fin 2)) :
    Sobolev ((m + js.length : ℕ) : ℝ) →L[ℂ] Sobolev (m : ℝ) :=
  (derivativeLinear m js).mkContinuous ((2 * Real.pi) ^ js.length)
    (derivativeSobolev_norm_le m js)

@[simp] theorem derivativeMap_apply (m : ℕ) (js : List (Fin 2))
    (u : Sobolev ((m + js.length : ℕ) : ℝ)) :
    derivativeMap m js u = derivativeSobolev m js u := rfl

theorem derivativeMap_opNorm_le (m : ℕ) (js : List (Fin 2)) :
    ‖derivativeMap m js‖ ≤ (2 * Real.pi) ^ js.length :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (derivativeSobolev_norm_le m js)

/-- On smooth input the new lower-order realization agrees with actual
physical differentiation, not only with a chosen sequence multiplier. -/
theorem derivativeMap_ofSmoothVector (m : ℕ) (js : List (Fin 2)) (u : SmoothVector) :
    derivativeMap m js (ofSmoothVector (m + js.length) u) =
      ofSmoothVector m (vectorDerivativeWord u js) := by
  apply Subtype.ext
  exact wordDerivative_ofSmoothVector (m + js.length) js (by omega) u

/-- A genuine time derivative in the source Sobolev order passes through
the constructed spatial derivative map into the stated lower order. -/
theorem hasDerivAt_derivativeMap (m : ℕ) (js : List (Fin 2))
    {u : ℝ → Sobolev ((m + js.length : ℕ) : ℝ)}
    {udot : Sobolev ((m + js.length : ℕ) : ℝ)} {t : ℝ}
    (h : HasDerivAt u udot t) :
    HasDerivAt (fun s => derivativeMap m js (u s)) (derivativeMap m js udot) t :=
  ((derivativeMap m js).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- All Sobolev orders imply actual absolute summability of every coordinate
word applied to each Fourier component. -/
theorem coefficients_rapid (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u)
    (i : Fin 2) : Rapid (fun k => fourier u k i) := by
  intro js
  let v : Sobolev 2 := derivativeSobolev 2 js ⟨u, hu (2 + js.length)⟩
  have hs := SobolevProduct.fourier_norm_summable v
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hs
  have hc : fourier v.val k = (js.map (symbol k)).prod • fourier u k :=
    derivativeSobolev_fourier 2 js ⟨u, hu (2 + js.length)⟩ k
  rw [hc]
  exact PiLp.norm_apply_le ((js.map (symbol k)).prod • fourier u k) i

/-- A specific smooth quotient representative, defined by the convergent
Fourier synthesis of the original integral coefficients. -/
def smoothRepresentative (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) : SmoothVector :=
  fun i => smoothSeries (fun k => fourier u k i) (coefficients_rapid u hu i)

theorem smoothRepresentative_fourier (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u)
    (k : Frequency) (i : Fin 2) :
    UnitAddTorus.mFourierCoeff (smoothRepresentative u hu i).val k = fourier u k i :=
  smoothSeries_fourier _ _ k

/-- Fourier uniqueness identifies the actual L2 class, not merely a formal
sequence of coefficients. -/
theorem smoothRepresentative_underlying (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) :
    vectorL2 (smoothRepresentative u hu) = u := by
  apply fourier.injective
  ext k i
  rw [vectorL2_fourier_component, smoothRepresentative_fourier]

/-- Equality holds in each actual weighted Sobolev space as well. -/
theorem smoothRepresentative_sobolev (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u)
    (m : ℕ) :
    ofSmoothVector m (smoothRepresentative u hu) = (⟨u, hu m⟩ : Sobolev (m : ℝ)) := by
  apply Subtype.ext
  exact smoothRepresentative_underlying u hu

/-- Smooth quotient representatives are unique as pointwise functions. -/
theorem smoothVector_injective : Function.Injective vectorL2 := by
  intro f g h
  funext i
  apply smoothScalar_eq_of_fourier_eq
  intro k
  rw [← vectorL2_fourier_component, ← vectorL2_fourier_component, h]

/-- The construction returns the original smooth field whenever it already
has a smooth representative. -/
theorem smoothRepresentative_of_smooth (f : SmoothVector) :
    smoothRepresentative (vectorL2 f) (fun n => vectorL2_hasOrder n f) = f :=
  smoothVector_injective (smoothRepresentative_underlying _ _)

/-- Existence of a smooth representative is equivalent to all natural
Sobolev orders for the actual torus L2 class. -/
theorem all_orders_iff_smooth_representative (u : TorusL2) :
    (∀ n : ℕ, HasOrder (n : ℝ) u) ↔ ∃ f : SmoothVector, vectorL2 f = u := by
  constructor
  · intro hu
    exact ⟨smoothRepresentative u hu, smoothRepresentative_underlying u hu⟩
  · rintro ⟨f, rfl⟩ n
    exact vectorL2_hasOrder n f


/-- The continuous representative of an almost-everywhere real class is
pointwise real. Positivity of Haar measure on open sets removes the null set. -/
theorem smoothRepresentative_real (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u)
    (hr : TorusReal.IsReal u) (i : Fin 2) (q : Torus) :
    conj ((smoothRepresentative u hu i).val q) = (smoothRepresentative u hu i).val q := by
  have hr' : TorusReal.IsReal (vectorL2 (smoothRepresentative u hu)) := by
    rwa [smoothRepresentative_underlying]
  have hae : (fun r : Torus => conj ((smoothRepresentative u hu i).val r)) =ᵐ[volume]
      (fun r : Torus => (smoothRepresentative u hu i).val r) := by
    filter_upwards [ofContinuous_component_ae (vectorContinuous (smoothRepresentative u hu)) i,
      hr' i] with r hval hreal
    change vectorL2 (smoothRepresentative u hu) i r = (smoothRepresentative u hu i).val r at hval
    simpa only [hval] using hreal
  have heq := ((continuous_star.comp (smoothRepresentative u hu i).val.continuous).ae_eq_iff_eq
    volume (smoothRepresentative u hu i).val.continuous).mp hae
  exact congrFun heq q

/-- The actual real planar representative is obtained by taking the real
parts of the synthesized smooth components. -/
def physicalRepresentative (u : TorusL2) (hu : ∀ n : ℕ, HasOrder (n : ℝ) u)
    (p : Plane) : Plane :=
  ((pullback (smoothRepresentative u hu 0).val p).re,
    (pullback (smoothRepresentative u hu 1).val p).re)

theorem physicalRepresentative_contDiff (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalRepresentative u hu) :=
  (Complex.reCLM.contDiff.comp (smoothRepresentative u hu 0).property).prodMk
    (Complex.reCLM.contDiff.comp (smoothRepresentative u hu 1).property)

theorem physicalRepresentative_periodic (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (p : Plane) (n : Periodization.Lattice) :
    physicalRepresentative u hu (p + Periodization.shift 1 n) = physicalRepresentative u hu p := by
  simp only [physicalRepresentative, pullback_shift]

/-- For a real class, complexification of the actual planar reconstruction
recovers the synthesized smooth quotient field exactly. -/
theorem physicalRepresentative_smooth (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hr : TorusReal.IsReal u) :
    ofPeriodicPlanar (physicalRepresentative u hu) (physicalRepresentative_contDiff u hu)
      (physicalRepresentative_periodic u hu) = smoothRepresentative u hu := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change ((pullback (smoothRepresentative u hu 0).val p).re : ℂ) =
      pullback (smoothRepresentative u hu 0).val p
    exact Complex.conj_eq_iff_re.mp (smoothRepresentative_real u hu hr 0 _)
  · change ((pullback (smoothRepresentative u hu 1).val p).re : ℂ) =
      pullback (smoothRepresentative u hu 1).val p
    exact Complex.conj_eq_iff_re.mp (smoothRepresentative_real u hu hr 1 _)

/-- The real physical field represents the prescribed actual L2 class. -/
theorem physicalRepresentative_underlying (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hr : TorusReal.IsReal u) :
    vectorL2 (ofPeriodicPlanar (physicalRepresentative u hu) (physicalRepresentative_contDiff u hu)
      (physicalRepresentative_periodic u hu)) = u := by
  rw [physicalRepresentative_smooth u hu hr, smoothRepresentative_underlying]

/-- The same exact identity holds in every genuine Sobolev norm. -/
theorem physicalRepresentative_sobolev (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hr : TorusReal.IsReal u) (m : ℕ) :
    planarSobolev m (physicalRepresentative u hu) (physicalRepresentative_contDiff u hu)
      (physicalRepresentative_periodic u hu) = (⟨u, hu m⟩ : Sobolev (m : ℝ)) := by
  apply Subtype.ext
  exact physicalRepresentative_underlying u hu hr

/-- Existence of a real smooth periodic representative is a conclusion from
actual reality and membership in all Sobolev orders. -/
theorem exists_real_smooth_representative (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hr : TorusReal.IsReal u) :
    ∃ v : Plane → Plane, ∃ hv : ContDiff ℝ (⊤ : ℕ∞) v,
      ∃ hp : ∀ p n, v (p + Periodization.shift 1 n) = v p,
        ∀ m : ℕ, planarSobolev m v hv hp = (⟨u, hu m⟩ : Sobolev (m : ℝ)) :=
  ⟨physicalRepresentative u hu, physicalRepresentative_contDiff u hu,
    physicalRepresentative_periodic u hu, physicalRepresentative_sobolev u hu hr⟩

/-- A Leray-fixed class reconstructs to a pointwise divergence-free smooth
quotient field. This is the converse spectral-to-physical step. -/
theorem smoothRepresentative_divergence_zero (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hP : leray u = u) :
    TorusSolenoidal.HasZeroDivergence (smoothRepresentative u hu) := by
  have hz : (TorusSolenoidal.divergenceScalar (smoothRepresentative u hu)).val = 0 := by
    apply TorusLaplacian.continuous_eq_zero_of_fourier_zero
    intro k
    rw [TorusSolenoidal.divergenceScalar_fourier, smoothRepresentative_underlying,
      (leray_eq_self_iff u).mp hP k, mul_zero]
  intro p
  exact congrArg (fun f : C(Torus, ℂ) => f (LocalTorusForcing.toTorus p)) hz

/-- The reconstructed real physical field has zero actual planar divergence
whenever the original class is fixed by the actual full Leray projection. -/
theorem physicalRepresentative_divergence_zero (u : TorusL2)
    (hu : ∀ n : ℕ, HasOrder (n : ℝ) u) (hr : TorusReal.IsReal u)
    (hP : leray u = u) (p : Plane) :
    PhysicalStress.divergence (physicalRepresentative u hu) p = 0 := by
  have hd := smoothRepresentative_divergence_zero u hu hP p
  change pullback (TorusSolenoidal.divergenceScalar (smoothRepresentative u hu)).val p = 0 at hd
  rw [← physicalRepresentative_smooth u hu hr, TorusSolenoidal.ofPeriodicPlanar_divergence] at hd
  exact_mod_cast hd

end FlowAnalysis.SobolevSmoothReconstruction
