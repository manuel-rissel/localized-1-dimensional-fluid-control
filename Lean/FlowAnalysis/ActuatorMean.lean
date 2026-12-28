module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteActuators
public import FlowAnalysis.TorusMean
public import FlowAnalysis.CompactMomentum

@[expose] public section

/-!
# Actual Haar means of the finite localized actuator family

The compact-to-periodic mean identification is proved using the actual
quotient integration formula and integer-lattice unfolding. Compact
solenoidal profiles have zero planar component integrals by integration
by parts. The actual negative Laplacians have zero Haar mean by their
proved Fourier differentiation formula. These results give zero actual
Bochner mean for all seven Sobolev actuator profiles and their real span.
The virtual mixed profiles and their extended span also have zero mean:
their actual physical convection is the divergence of a smooth periodic
stress, whose genuine zero Fourier coefficient is already proved to vanish.
-/

noncomputable section

namespace FlowAnalysis.ActuatorMean

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens CoreTransportSobolev PhysicalStress Periodization
open LocalCoreTransport Cutoff LargePeriodicStationarity ViscousProfiles FiniteActuators
open PeriodicVortices

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual componentwise Bochner mean, bundled as a real-linear map
on the genuine Sobolev space. Linearity is proved through the already
identified zero Fourier coefficient. -/
def meanLinear (s : ℝ) : Sobolev s →ₗ[ℝ] Coefficient where
  toFun u := mean u.1
  map_add' u v := by
    simp only [← fourier_zero_eq_mean]
    change fourier (u.1 + v.1) 0 = fourier u.1 0 + fourier v.1 0
    rw [map_add]
    rfl
  map_smul' c u := by
    simp only [← fourier_zero_eq_mean]
    change fourier (c • u.1) 0 = c • fourier u.1 0
    exact congrArg (fun f : FourierL2 => f 0)
      ((fourier.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul c u.1)

@[simp] theorem meanLinear_apply (s : ℝ) (u : Sobolev s) : meanLinear s u = mean u.1 := rfl

/-- Actual quotient Haar mean equals the real first-component integral
over a unit fundamental cell. -/
theorem planarSobolev_mean_first (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) :
    mean (planarSobolev m u hu hp).1 0 =
      (((∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), (u p).1) : ℝ) : ℂ) := by
  change mean (ofContinuous (vectorContinuous (ofPeriodicPlanar u hu hp))) 0 = _
  rw [ofContinuous_mean]
  rw [TorusIntegration.integral_eq_cell _ (by fun_prop) 0 0]
  simp only [zero_add]
  change (∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), ((u p).1 : ℂ)) = _
  exact integral_complex_ofReal

theorem planarSobolev_mean_second (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) :
    mean (planarSobolev m u hu hp).1 1 =
      (((∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), (u p).2) : ℝ) : ℂ) := by
  change mean (ofContinuous (vectorContinuous (ofPeriodicPlanar u hu hp))) 1 = _
  rw [ofContinuous_mean]
  rw [TorusIntegration.integral_eq_cell _ (by fun_prop) 0 0]
  simp only [zero_add]
  change (∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), ((u p).2 : ℂ)) = _
  exact integral_complex_ofReal

/-- The actual mean of a periodized compact field is zero when its actual
planar component integrals are zero. No size restriction on support is used. -/
theorem planarSobolev_mean_zero_of_periodize (m : ℕ) (u f : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (heq : u = periodizeVector 1 f)
    (h₁ : (∫ p, (f p).1) = 0) (h₂ : (∫ p, (f p).2) = 0) :
    mean (planarSobolev m u hu hp).1 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mean (planarSobolev m u hu hp).1 0 = (0 : ℂ)
    rw [planarSobolev_mean_first m u hu hp, heq]
    change (((∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1),
      periodize 1 (fun q => (f q).1) p) : ℝ) : ℂ) = 0
    have hcell := PeriodizationUnfolding.integral_periodize_closedCell hf.fst.continuous
      (compactSupport_first hc) 0 0
    simp only [zero_add] at hcell
    rw [hcell, h₁, Complex.ofReal_zero]
  · change mean (planarSobolev m u hu hp).1 1 = (0 : ℂ)
    rw [planarSobolev_mean_second m u hu hp, heq]
    change (((∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1),
      periodize 1 (fun q => (f q).2) p) : ℝ) : ℂ) = 0
    have hcell := PeriodizationUnfolding.integral_periodize_closedCell hf.snd.continuous
      (compactSupport_second hc) 0 0
    simp only [zero_add] at hcell
    rw [hcell, h₂, Complex.ofReal_zero]

/-- Compact solenoidality supplies the planar zero integrals by the actual
integration-by-parts theorem, before quotient mean transport is applied. -/
theorem planarSobolev_mean_zero_of_compact_solenoidal_periodize
    (m : ℕ) (u f : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hdiv : ∀ p, PhysicalStress.divergence f p = 0) (heq : u = periodizeVector 1 f) :
    mean (planarSobolev m u hu hp).1 = 0 := by
  have hzero := CompactMomentum.solenoidal_integrals_zero (fun p => (f p).1)
    (fun p => (f p).2) (hf.fst.of_le (by simp)) (hf.snd.of_le (by simp))
    (compactSupport_first hc) (compactSupport_second hc) hdiv
  exact planarSobolev_mean_zero_of_periodize m u f hu hp hf hc heq hzero.1 hzero.2

theorem periodicLarge_mean_zero (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) :
    mean (planarSobolev m (periodicLarge a c) (periodicLarge_contDiff ha c)
      (periodicLarge_periodic a c)).1 = 0 :=
  planarSobolev_mean_zero_of_compact_solenoidal_periodize m _ (largeV a c.1 c.2)
    (periodicLarge_contDiff ha c) (periodicLarge_periodic a c)
    (largeV_contDiff ha c.1 c.2) (largeV_hasCompactSupport ha c.1 c.2)
    (PeriodicCoreField.largeV_divergence ha c) rfl

/-- Every actual smooth periodic negative Laplacian has zero Haar mean,
including fields whose own mean need not vanish. -/
theorem viscousSobolev_mean_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    mean (viscousSobolev m u hu hp).1 = 0 := by
  rw [viscousSobolev_eq_smooth]
  exact TorusLaplacian.negativeLaplacianSmooth_mean_zero (ofPeriodicPlanar u hu hp)

/-- All seven actual localized actuator profiles have zero genuine Haar
mean in every integer Sobolev order. No small-support parameter is needed. -/
theorem profile_mean_zero (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    mean (profile m ha hR i).1 = 0 := by
  fin_cases i
  · exact periodicLarge_mean_zero m ha 0
  · exact periodicLarge_mean_zero m ha (a, 0)
  · exact periodicLarge_mean_zero m ha (0, a)
  · exact viscousSobolev_mean_zero m _ (periodicLarge_contDiff ha 0)
      (periodicLarge_periodic a 0)
  · exact viscousSobolev_mean_zero m _ (periodicLarge_contDiff ha (a, 0))
      (periodicLarge_periodic a (a, 0))
  · exact viscousSobolev_mean_zero m _ (periodicLarge_contDiff ha (0, a))
      (periodicLarge_periodic a (0, a))
  · exact planarSobolev_mean_zero_of_compact_solenoidal_periodize m _ (smallW R)
      (physicalProfile_contDiff ha hR 6) (physicalProfile_periodic a R 6)
      (smallW_contDiff R) (smallW_hasCompactSupport hR) (VortexTransport.smallW_divergence R)
      (physicalProfile_eq_periodize ha R 6)

theorem actuatorSpace_le_meanKernel (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    actuatorSpace m ha hR ≤ LinearMap.ker (meanLinear (m : ℝ)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact profile_mean_zero m ha hR i

/-- Every actual real linear combination of the seven localized profiles
has zero Bochner mean; this follows from the proved linearity of that mean. -/
theorem actuatorSpace_mean_zero (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {u : Sobolev (m : ℝ)} (hu : u ∈ actuatorSpace m ha hR) : mean u.1 = 0 :=
  actuatorSpace_le_meanKernel m ha hR hu

/-- The canonical quotient realization of a real symmetric physical
stress. Its entries are actual descended smooth periodic functions. -/
def stressTensor (S : PhysicalStress.Entry → Plane → ℝ)
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e))
    (hp : ∀ e p n, S e (p + shift 1 n) = S e p) : TorusTensorDerivatives.SmoothTensor :=
  ![![ofRealPeriodic (S .nn) (hS .nn) (hp .nn),
      ofRealPeriodic (S .ne) (hS .ne) (hp .ne)],
    ![ofRealPeriodic (S .ne) (hS .ne) (hp .ne),
      ofRealPeriodic (S .ee) (hS .ee) (hp .ee)]]

/-- Actual physical and quotient stress divergence agree, including the
real-to-complex derivative identification. -/
theorem ofPeriodicPlanar_stressDivergence (S : PhysicalStress.Entry → Plane → ℝ)
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e))
    (hp : ∀ e p n, S e (p + shift 1 n) = S e p) :
    ofPeriodicPlanar (stressDivergence S) (stressDivergence_contDiff hS)
      (stressDivergence_shift hp) = TorusTensorDerivatives.divergence (stressTensor S hS hp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change ((directional (S .nn) (1, 0) p + directional (S .ne) (0, 1) p : ℝ) : ℂ) =
      fderiv ℝ (fun q => (S .nn q : ℂ)) p (1, 0) +
        fderiv ℝ (fun q => (S .ne q : ℂ)) p (0, 1)
    rw [TorusSolenoidal.fderiv_complexify ((hS .nn).differentiable (by simp) p),
      TorusSolenoidal.fderiv_complexify ((hS .ne).differentiable (by simp) p)]
    simp only [directional, Complex.ofReal_add]
  · change ((directional (S .ne) (1, 0) p + directional (S .ee) (0, 1) p : ℝ) : ℂ) =
      fderiv ℝ (fun q => (S .ne q : ℂ)) p (1, 0) +
        fderiv ℝ (fun q => (S .ee q : ℂ)) p (0, 1)
    rw [TorusSolenoidal.fderiv_complexify ((hS .ne).differentiable (by simp) p),
      TorusSolenoidal.fderiv_complexify ((hS .ee).differentiable (by simp) p)]
    simp only [directional, Complex.ofReal_add]

/-- The divergence of every actual smooth periodic symmetric stress has
zero genuine Haar mean in every integer Sobolev order. -/
theorem stressDivergence_mean_zero (m : ℕ) (S : PhysicalStress.Entry → Plane → ℝ)
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e))
    (hp : ∀ e p n, S e (p + shift 1 n) = S e p) :
    mean (planarSobolev m (stressDivergence S) (stressDivergence_contDiff hS)
      (stressDivergence_shift hp)).1 = 0 := by
  change mean (vectorL2 (ofPeriodicPlanar (stressDivergence S)
    (stressDivergence_contDiff hS) (stressDivergence_shift hp))) = 0
  rw [ofPeriodicPlanar_stressDivergence]
  exact TorusTensorDerivatives.divergence_mean_zero (stressTensor S hS hp)

/-- The actual projected mixed convection has zero Haar mean whenever
both smooth periodic physical inputs are divergence free. The proof forms
their actual mixed stress and uses that the full Leray projection preserves
the mean; the zero mode is not removed by definition. -/
theorem projectedMixed_mean_zero (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hUd : ∀ p, PhysicalStress.divergence U p = 0)
    (hvd : ∀ p, PhysicalStress.divergence v p = 0) :
    mean (projectedMixed m U v hU hv hUp hvp).1 = 0 := by
  have hS := VortexTransport.mixedStress_contDiff hU hv
  have hp : ∀ e p n, mixedStress U v e (p + shift 1 n) = mixedStress U v e p := by
    intro e p n
    simp only [mixedStress, hUp, hvp]
  have heq : physicalMixed U v = stressDivergence (mixedStress U v) := by
    funext p
    exact (mixedStress_divergence_of_solenoidal
      (hU.differentiable (by simp) p) (hv.differentiable (by simp) p) (hUd p) (hvd p)).symm
  unfold projectedMixed
  rw [projection_mean, planarSobolev_congr m _ _ (physicalMixed_contDiff hU hv)
    (stressDivergence_contDiff hS) (physicalMixed_periodic hUp hvp)
    (stressDivergence_shift hp) heq]
  exact stressDivergence_mean_zero m (mixedStress U v) hS hp

theorem mixedProfile_mean_zero (m : ℕ) {a : ℝ} (ha : 0 < a) (c d : Plane) :
    mean (mixedProfile m ha c d).1 = 0 :=
  projectedMixed_mean_zero m (periodicLarge a c) (periodicLarge a d)
    (periodicLarge_contDiff ha c) (periodicLarge_contDiff ha d)
    (periodicLarge_periodic a c) (periodicLarge_periodic a d)
    (periodicLarge_divergence ha c) (periodicLarge_divergence ha d)

theorem extendedProfile_mean_zero (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 10) : mean (extendedProfile m ha hR i).1 = 0 := by
  fin_cases i
  · exact profile_mean_zero m ha hR 0
  · exact profile_mean_zero m ha hR 1
  · exact profile_mean_zero m ha hR 2
  · exact profile_mean_zero m ha hR 3
  · exact profile_mean_zero m ha hR 4
  · exact profile_mean_zero m ha hR 5
  · exact profile_mean_zero m ha hR 6
  · exact mixedProfile_mean_zero m ha 0 (a, 0)
  · exact mixedProfile_mean_zero m ha 0 (0, a)
  · exact mixedProfile_mean_zero m ha (a, 0) (0, a)

theorem extendedSpace_le_meanKernel (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    extendedSpace m ha hR ≤ LinearMap.ker (meanLinear (m : ℝ)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact extendedProfile_mean_zero m ha hR i

theorem extendedSpace_mean_zero (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {u : Sobolev (m : ℝ)} (hu : u ∈ extendedSpace m ha hR) : mean u.1 = 0 :=
  extendedSpace_le_meanKernel m ha hR hu

end FlowAnalysis.ActuatorMean
