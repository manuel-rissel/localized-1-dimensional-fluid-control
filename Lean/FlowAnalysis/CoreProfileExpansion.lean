module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalQuadratic
public import FlowAnalysis.LargePeriodicStationarity
public import FlowAnalysis.PeriodicCoreField

@[expose] public section

/-!
# The actual constant-core field in the three large-profile basis

The starting field is `PeriodicCoreField.periodicCoreField`, namely the
periodization of the original cutoff expression. Compact periodization
linearity proves its equality to the three-profile combination, with all
signs and centers explicit. The Sobolev and quadratic identities are then
consequences for this same physical field, not for a replacement definition.

The quadratic identity uses the proved Euler stationarity of each actual
large periodic vortex. Its geometric hypothesis is `10 * a < 1`, ensuring
that distinct copies of a radius-`5a` large vortex have no cross interaction.
The three mixed terms already include both transport orders.
-/

noncomputable section

namespace FlowAnalysis.CoreProfileExpansion

open TorusSobolev Periodization PeriodicVortices LocalCoreTransport
open CoreTransportSobolev PhysicalQuadratic LargePeriodicStationarity
open PeriodicCoreField

abbrev Plane := ℝ × ℝ

/-- Actual compact vector periodization commutes with addition. -/
theorem periodizeVector_add {L : ℝ} (hL : 0 < L) {u v : Plane → Plane}
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    periodizeVector L (fun p => u p + v p) =
      fun p => periodizeVector L u p + periodizeVector L v p := by
  funext p
  apply Prod.ext
  · exact congrFun (periodize_add hL (compactSupport_first hu) (compactSupport_first hv)) p
  · exact congrFun (periodize_add hL (compactSupport_second hu) (compactSupport_second hv)) p

theorem periodizeVector_smul (L : ℝ) (u : Plane → Plane) (c : ℝ) :
    periodizeVector L (fun p => c • u p) = fun p => c • periodizeVector L u p := by
  funext p
  apply Prod.ext
  · exact congrFun (periodize_smul_const L (fun q => (u q).1) c) p
  · exact congrFun (periodize_smul_const L (fun q => (u q).2) c) p

theorem periodizeVector_sub {L : ℝ} (hL : 0 < L) {u v : Plane → Plane}
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    periodizeVector L (fun p => u p - v p) =
      fun p => periodizeVector L u p - periodizeVector L v p := by
  funext p
  apply Prod.ext
  · exact congrFun (periodize_sub hL (compactSupport_first hu) (compactSupport_first hv)) p
  · exact congrFun (periodize_sub hL (compactSupport_second hu) (compactSupport_second hv)) p

theorem periodizeVector_combination3 {L : ℝ} (hL : 0 < L)
    {u₀ u₁ u₂ : Plane → Plane} (h₀ : HasCompactSupport u₀)
    (h₁ : HasCompactSupport u₁) (h₂ : HasCompactSupport u₂) (c₀ c₁ c₂ : ℝ) :
    periodizeVector L (combination3 u₀ u₁ u₂ c₀ c₁ c₂) =
      combination3 (periodizeVector L u₀) (periodizeVector L u₁)
        (periodizeVector L u₂) c₀ c₁ c₂ := by
  have hc₀ : HasCompactSupport (fun p => c₀ • u₀ p) :=
    h₀.comp_left (g := fun v : Plane => c₀ • v) (by simp)
  have hc₁ : HasCompactSupport (fun p => c₁ • u₁ p) :=
    h₁.comp_left (g := fun v : Plane => c₁ • v) (by simp)
  have hc₂ : HasCompactSupport (fun p => c₂ • u₂ p) :=
    h₂.comp_left (g := fun v : Plane => c₂ • v) (by simp)
  have hc₀₁ : HasCompactSupport (fun p => c₀ • u₀ p + c₁ • u₁ p) := hc₀.add hc₁
  unfold combination3
  rw [periodizeVector_add hL hc₀₁ hc₂,
    periodizeVector_add hL hc₀ hc₁, periodizeVector_smul,
    periodizeVector_smul, periodizeVector_smul]

/-- Algebraic expansion of the original planar cutoff expression. No
division cancellation and hence no nonzero-radius hypothesis is needed. -/
theorem commonCoreField_eq_combination3 (a : ℝ) (z : Plane) :
    Cutoff.commonCoreField a z.1 z.2 =
      combination3 (Cutoff.largeV a 0 0) (Cutoff.largeV a a 0)
        (Cutoff.largeV a 0 a) ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a) := by
  funext p
  apply Prod.ext <;>
    simp only [Cutoff.commonCoreField, combination3, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The actual defined periodic core has the stated coefficients
in the center order `(0,0)`, `(a,0)`, `(0,a)`. -/
theorem periodicCoreField_eq_combination3 {a : ℝ} (ha : 0 < a) (z : Plane) :
    periodicCoreField a z =
      combination3 (periodicLarge a 0) (periodicLarge a (a, 0))
        (periodicLarge a (0, a)) ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a) := by
  unfold periodicCoreField
  rw [commonCoreField_eq_combination3]
  exact periodizeVector_combination3 zero_lt_one (Cutoff.largeV_hasCompactSupport ha 0 0)
    (Cutoff.largeV_hasCompactSupport ha a 0) (Cutoff.largeV_hasCompactSupport ha 0 a)
    ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)

/-- Canonical Sobolev realization of the actual original periodic core. -/
def coreSobolev (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) : Sobolev (m : ℝ) :=
  planarSobolev m (periodicCoreField a z)
    (periodicCoreField_contDiff ha z) (periodicCoreField_periodic a z)

theorem coreSobolev_eq_combination3 (m : ℕ) {a : ℝ} (ha : 0 < a) (z : Plane) :
    coreSobolev m ha z =
      ((z.2 - z.1) / a) • largeSobolev m ha 0 +
      (-z.2 / a) • largeSobolev m ha (a, 0) +
      (z.1 / a) • largeSobolev m ha (0, a) := by
  unfold coreSobolev
  rw [planarSobolev_congr m _ _ _
    (combination3_contDiff (periodicLarge_contDiff ha 0)
      (periodicLarge_contDiff ha (a, 0)) (periodicLarge_contDiff ha (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)) _
    (combination3_periodic (periodicLarge_periodic a 0)
      (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a))
    (periodicCoreField_eq_combination3 ha z)]
  exact planarSobolev_combination3 m _ _ _
    (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (a, 0))
    (periodicLarge_contDiff ha (0, a)) (periodicLarge_periodic a 0)
    (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
    ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)

theorem scaled_coreSobolev_eq_combination3 (m : ℕ) {a : ℝ} (ha : 0 < a)
    (z : Plane) (κ : ℝ) :
    planarSobolev m (fun p => κ • periodicCoreField a z p)
      (contDiff_const.fun_smul (periodicCoreField_contDiff ha z))
      (fun p n => congrArg (fun v : Plane => κ • v) (periodicCoreField_periodic a z p n)) =
      (κ * ((z.2 - z.1) / a)) • largeSobolev m ha 0 +
      (κ * (-z.2 / a)) • largeSobolev m ha (a, 0) +
      (κ * (z.1 / a)) • largeSobolev m ha (0, a) := by
  rw [planarSobolev_smul m _ (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z) κ]
  change κ • coreSobolev m ha z = _
  rw [coreSobolev_eq_combination3 m ha z]
  simp only [smul_add, smul_smul]

/-- The large-profile stationarity result is exactly stationarity for the
independently defined actual physical quadratic operator. -/
theorem selfConvection_periodicLarge_eq_zero (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    selfConvection m (periodicLarge a c) (periodicLarge_contDiff ha c)
      (periodicLarge_periodic a c) = 0 :=
  projected_largeSelfTransport_eq_zero m ha hsmall c

/-- Actual core self convection has exactly these three mixed directions;
the diagonal terms vanish by the proved large-vortex stationarity theorem. -/
theorem coreSelfConvection_eq_mixed (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (z : Plane) :
    selfConvection m (periodicCoreField a z) (periodicCoreField_contDiff ha z)
      (periodicCoreField_periodic a z) =
      (((z.2 - z.1) / a) * (-z.2 / a)) •
        projectedMixed m (periodicLarge a 0) (periodicLarge a (a, 0))
          (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (a, 0))
          (periodicLarge_periodic a 0) (periodicLarge_periodic a (a, 0)) +
      (((z.2 - z.1) / a) * (z.1 / a)) •
        projectedMixed m (periodicLarge a 0) (periodicLarge a (0, a))
          (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (0, a))
          (periodicLarge_periodic a 0) (periodicLarge_periodic a (0, a)) +
      ((-z.2 / a) * (z.1 / a)) •
        projectedMixed m (periodicLarge a (a, 0)) (periodicLarge a (0, a))
          (periodicLarge_contDiff ha (a, 0)) (periodicLarge_contDiff ha (0, a))
          (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a)) := by
  rw [selfConvection_congr m _ _ _
    (combination3_contDiff (periodicLarge_contDiff ha 0)
      (periodicLarge_contDiff ha (a, 0)) (periodicLarge_contDiff ha (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)) _
    (combination3_periodic (periodicLarge_periodic a 0)
      (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
      ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a))
    (periodicCoreField_eq_combination3 ha z)]
  exact selfConvection_combination3_of_stationary m _ _ _
    (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (a, 0))
    (periodicLarge_contDiff ha (0, a)) (periodicLarge_periodic a 0)
    (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a))
    (selfConvection_periodicLarge_eq_zero m ha hsmall 0)
    (selfConvection_periodicLarge_eq_zero m ha hsmall (a, 0))
    (selfConvection_periodicLarge_eq_zero m ha hsmall (0, a))
    ((z.2 - z.1) / a) (-z.2 / a) (z.1 / a)

/-- Rescaling the same physical core multiplies every mixed coefficient
by `κ^2`, as required for the accelerated reference background. -/
theorem scaled_coreSelfConvection_eq_mixed (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (z : Plane) (κ : ℝ) :
    selfConvection m (fun p => κ • periodicCoreField a z p)
      (contDiff_const.fun_smul (periodicCoreField_contDiff ha z))
      (fun p n => congrArg (fun v : Plane => κ • v) (periodicCoreField_periodic a z p n)) =
      (κ ^ 2 * (((z.2 - z.1) / a) * (-z.2 / a))) •
        projectedMixed m (periodicLarge a 0) (periodicLarge a (a, 0))
          (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (a, 0))
          (periodicLarge_periodic a 0) (periodicLarge_periodic a (a, 0)) +
      (κ ^ 2 * (((z.2 - z.1) / a) * (z.1 / a))) •
        projectedMixed m (periodicLarge a 0) (periodicLarge a (0, a))
          (periodicLarge_contDiff ha 0) (periodicLarge_contDiff ha (0, a))
          (periodicLarge_periodic a 0) (periodicLarge_periodic a (0, a)) +
      (κ ^ 2 * ((-z.2 / a) * (z.1 / a))) •
        projectedMixed m (periodicLarge a (a, 0)) (periodicLarge a (0, a))
          (periodicLarge_contDiff ha (a, 0)) (periodicLarge_contDiff ha (0, a))
          (periodicLarge_periodic a (a, 0)) (periodicLarge_periodic a (0, a)) := by
  rw [selfConvection_smul m _ (periodicCoreField_contDiff ha z)
    (periodicCoreField_periodic a z) κ, coreSelfConvection_eq_mixed m ha hsmall z]
  simp only [smul_add, smul_smul]

end FlowAnalysis.CoreProfileExpansion
