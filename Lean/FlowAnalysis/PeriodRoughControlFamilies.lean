module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodRoughTrajectories
public import FlowAnalysis.PeriodWeakDivergence
public import FlowAnalysis.PeriodControlFamilies
public import FlowAnalysis.RoughInitialControlFamilies

@[expose] public section

/-!
# Fixed localized control families for rough data at arbitrary positive period

Profiles are chosen before viscosity, regularity, standard solution data,
initial state, target, time and accuracy. Initial and target states are actual
rough period-L quotient classes. Reality and weak divergence are native
almost-everywhere and integral conditions. Endpoint error is in the ordinary-
volume physical Fourier norm at every nonnegative real order.

The standard evolution properties are explicit parameters. No
period change or rough-target adapter is left as a hypothesis in this file.
-/

noncomputable section

namespace FlowAnalysis.PeriodRoughControlFamilies

open Set PeriodGeometry PeriodRealSobolev TorusSobolev PhysicalStress
open PhysicalActuatorCoefficients PhysicalEndpointExtension RealOrderPhysicalTrajectories
open scoped NNReal

abbrev Plane := ℝ × ℝ

theorem normalize_isReal {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r)
    (hu : PeriodL2.IsReal hL u.val) :
    TorusReal.IsReal (normalize hL r u).val := by
  change TorusReal.IsReal (L⁻¹ • PeriodL2.pullback hL u.val)
  exact PeriodL2.unit_isReal_smul _ ((PeriodL2.isReal_pullback_iff hL u.val).mpr hu)

theorem normalize_isWeaklySolenoidal {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r)
    (hu : PeriodWeakDivergence.IsWeaklySolenoidal hL u.val) :
    TorusWeakDivergence.IsWeaklySolenoidal (normalize hL r u).val := by
  change TorusWeakDivergence.IsWeaklySolenoidal (L⁻¹ • PeriodL2.pullback hL u.val)
  exact PeriodWeakDivergence.unit_isWeaklySolenoidal_smul _
    ((PeriodWeakDivergence.isWeaklySolenoidal_pullback_iff hL u.val).mpr hu)

theorem mean_normalize {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r) :
    TorusFourier.mean (normalize hL r u).val = L⁻¹ • PeriodL2.mean hL u.val := by
  change ActuatorMean.meanLinear r (L⁻¹ • coordinate hL r u) = _
  rw [map_smul, ActuatorMean.meanLinear_apply, coordinate_underlying,
    ← PeriodL2.mean_pullback]

theorem endpoint_error_le {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (y : Sobolev r) (u : Space hL r) :
    volumeNorm hL r hr (PeriodRealSobolev.rescale hL r y - u) ≤
      L ^ 2 * PeriodRealWeights.upper L r * ‖y - normalize hL r u‖ := by
  have he : PeriodRealSobolev.rescale hL r y - u =
      PeriodRealSobolev.rescale hL r (y - normalize hL r u) := by
    rw [map_sub, rescale_normalize]
  rw [he]
  exact volumeNorm_rescale_le hL r hr _

private theorem scaled_support {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (g : RealSmoothSobolev.SmoothField)
    (hg : tsupport (PhysicalMean.quotient g (RealSmoothSobolev.smooth _)
      (RealSmoothSobolev.periodic _)) ⊆ (torusScale hL) ⁻¹' ω) :
    tsupport (PeriodGeometry.quotient hL (PeriodGeometry.rescale hL g)) ⊆ ω := by
  apply (quotient_support_rescale hL g (isClosed_tsupport _) (Subset.refl _)).trans
  rintro q ⟨p, hp, rfl⟩
  exact hg hp

/-- Seven fixed localized solenoidal zero-mean profiles, on the genuine
period-L rough phase space, with exact endpoint mean compatibility. -/
theorem exists_seven_family {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → PeriodGeometry.Field L,
      (∀ i, tsupport (PeriodGeometry.quotient hL (g i)) ⊆ ω) ∧
      FiniteDimensional ℝ (PeriodControlFamilies.physicalSpan g) ∧
      Module.finrank ℝ (PeriodControlFamilies.physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PeriodFourier.physicalMean hL (g i) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData (ν / L ^ 2))
        (_D : SmoothForcedEvolution.Data (ν / L ^ 2)) (r : ℝ) (hr : 0 ≤ r), 0 ≤ ν →
        ∀ (Ψ : ℝ≥0 → Phase ((controlOrder r : ℕ) : ℝ) →
          Phase ((controlOrder r : ℕ) : ℝ)),
          Compatible C.toFreeData (controlOrder r) Ψ →
          (∀ t, Continuous (Ψ t)) →
          (∀ (v : RealSmoothSobolev.SmoothField)
            (hv : ∀ p, divergence (v : Plane → Plane) p = 0),
            ContinuousAt
              (fun p : ℝ≥0 × Phase ((controlOrder r : ℕ) : ℝ) => Ψ p.1 p.2)
              (0, ofSmooth (controlOrder r) v hv)) →
          ∀ (x : Space hL ((0 : ℕ) : ℝ))
            (_free : RoughPhysicalTrajectories.RegularizingFreeCurve
              (ν / L ^ 2) (normalize hL ((0 : ℕ) : ℝ) x)) (u₁ : Space hL r),
            PeriodL2.IsReal hL u₁.val →
            PeriodWeakDivergence.IsWeaklySolenoidal hL u₁.val →
            PeriodL2.mean hL u₁.val = PeriodL2.mean hL x.val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Space hL r,
                ∃ w : PeriodRoughTrajectories.Trajectory hL r ν
                    (PeriodControlFamilies.physicalSpan g) T x y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, PeriodGeometry.toTorus L p ∉ ω →
                        (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PeriodFourier.physicalMean hL (w.force t) = 0) ∧
                      volumeNorm hL r hr (y - u₁) < ε := by
  have hopen : IsOpen ((torusScale hL) ⁻¹' ω) := hω.preimage (torusScale hL).continuous
  have hnonempty : ((torusScale hL) ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨(torusScale hL).symm q, by simpa only [mem_preimage,
      (torusScale hL).apply_symm_apply] using hq⟩
  obtain ⟨g, hg, _, _, hdiv, hmean, hcontrol⟩ :=
    RoughInitialControlFamilies.exists_seven_family hopen hnonempty
  let G : Fin 7 → PeriodGeometry.Field L := fun i => PeriodGeometry.rescale hL (g i)
  refine ⟨G, fun i => scaled_support hL (g i) (hg i),
    PeriodControlFamilies.physicalSpan_finiteDimensional G,
    PeriodControlFamilies.physicalSpan_finrank_le G, ?_, ?_, ?_⟩
  · intro i p
    rw [show G i = PeriodGeometry.rescale hL (g i) from rfl,
      PeriodDifferential.divergence_rescale]
    exact hdiv i _
  · intro i
    rw [show G i = PeriodGeometry.rescale hL (g i) from rfl,
      PeriodFourier.physicalMean_rescale, hmean i, smul_zero]
  · intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint x free u₁ hr₁ hd₁ hsame T ε hT hε
    have hK : 0 < L ^ 2 * PeriodRealWeights.upper L r :=
      mul_pos (sq_pos_of_pos hL) (PeriodRealWeights.upper_pos L r)
    have hm : TorusFourier.mean (normalize hL r u₁).val =
        TorusFourier.mean (normalize hL ((0 : ℕ) : ℝ) x).val := by
      rw [mean_normalize, mean_normalize, hsame]
    obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ := hcontrol
      (ν / L ^ 2) C D r hr (div_nonneg hν (sq_nonneg L)) Ψ hcompatible hcontinuous hjoint
      (normalize hL ((0 : ℕ) : ℝ) x) free (normalize hL r u₁)
      (normalize_isReal hL r u₁ hr₁) (normalize_isWeaklySolenoidal hL r u₁ hd₁) hm
      T (ε / (L ^ 2 * PeriodRealWeights.upper L r)) hT (div_pos hε hK)
    have hE : PeriodControl.space hL (PhysicalActuatorCoefficients.physicalSpan g) =
        PeriodControlFamilies.physicalSpan G := PeriodControl.space_span hL g
    let W := (PeriodRoughTrajectories.trajectoryRescale hL w).relabel
      hE.le (rescale_normalize hL ((0 : ℕ) : ℝ) x) rfl
    refine ⟨PeriodRealSobolev.rescale hL r y, W, c, hc, ?_, ?_, ?_, ?_⟩
    · intro t
      exact PeriodRoughTrajectories.trajectoryRescale_coefficients hL w g c hrec t
    · intro t p hp
      exact PeriodControl.rescale_zero_outside hL (w.force t) (houtside t) p hp
    · intro t
      change PeriodFourier.physicalMean hL (PeriodGeometry.rescale hL (w.force t)) = 0
      rw [PeriodFourier.physicalMean_rescale, hforceMean t, smul_zero]
    · calc
        volumeNorm hL r hr (PeriodRealSobolev.rescale hL r y - u₁) ≤
            (L ^ 2 * PeriodRealWeights.upper L r) * ‖y - normalize hL r u₁‖ :=
          endpoint_error_le hL r hr y u₁
        _ < (L ^ 2 * PeriodRealWeights.upper L r) *
            (ε / (L ^ 2 * PeriodRealWeights.upper L r)) := mul_lt_mul_of_pos_left hclose hK
        _ = ε := mul_div_cancel₀ _ hK.ne'

/-- Nine fixed localized profiles permit arbitrary endpoint means. -/
theorem exists_nine_family {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → PeriodGeometry.Field L,
      (∀ i, tsupport (PeriodGeometry.quotient hL (g i)) ⊆ ω) ∧
      FiniteDimensional ℝ (PeriodControlFamilies.physicalSpan g) ∧
      Module.finrank ℝ (PeriodControlFamilies.physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData (ν / L ^ 2))
        (_D : SmoothForcedEvolution.Data (ν / L ^ 2)) (r : ℝ) (hr : 0 ≤ r), 0 ≤ ν →
        ∀ (Ψ : ℝ≥0 → Phase ((controlOrder r : ℕ) : ℝ) →
          Phase ((controlOrder r : ℕ) : ℝ)),
          Compatible C.toFreeData (controlOrder r) Ψ →
          (∀ t, Continuous (Ψ t)) →
          (∀ (v : RealSmoothSobolev.SmoothField)
            (hv : ∀ p, divergence (v : Plane → Plane) p = 0),
            ContinuousAt
              (fun p : ℝ≥0 × Phase ((controlOrder r : ℕ) : ℝ) => Ψ p.1 p.2)
              (0, ofSmooth (controlOrder r) v hv)) →
          ∀ (x : Space hL ((0 : ℕ) : ℝ))
            (_free : RoughPhysicalTrajectories.RegularizingFreeCurve
              (ν / L ^ 2) (normalize hL ((0 : ℕ) : ℝ) x)) (u₁ : Space hL r),
            PeriodL2.IsReal hL u₁.val →
            PeriodWeakDivergence.IsWeaklySolenoidal hL u₁.val →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Space hL r,
                ∃ w : PeriodRoughTrajectories.Trajectory hL r ν
                    (PeriodControlFamilies.physicalSpan g) T x y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, PeriodGeometry.toTorus L p ∉ ω →
                        (w.force t : Plane → Plane) p = 0) ∧
                      volumeNorm hL r hr (y - u₁) < ε := by
  have hopen : IsOpen ((torusScale hL) ⁻¹' ω) := hω.preimage (torusScale hL).continuous
  have hnonempty : ((torusScale hL) ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨(torusScale hL).symm q, by simpa only [mem_preimage,
      (torusScale hL).apply_symm_apply] using hq⟩
  obtain ⟨g, hg, _, _, hcontrol⟩ :=
    RoughInitialControlFamilies.exists_nine_family hopen hnonempty
  let G : Fin 9 → PeriodGeometry.Field L := fun i => PeriodGeometry.rescale hL (g i)
  refine ⟨G, fun i => scaled_support hL (g i) (hg i),
    PeriodControlFamilies.physicalSpan_finiteDimensional G,
    PeriodControlFamilies.physicalSpan_finrank_le G, ?_⟩
  intro ν C D r hr hν Ψ hcompatible hcontinuous hjoint x free u₁ hr₁ hd₁ T ε hT hε
  have hK : 0 < L ^ 2 * PeriodRealWeights.upper L r :=
    mul_pos (sq_pos_of_pos hL) (PeriodRealWeights.upper_pos L r)
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ := hcontrol
    (ν / L ^ 2) C D r hr (div_nonneg hν (sq_nonneg L)) Ψ hcompatible hcontinuous hjoint
    (normalize hL ((0 : ℕ) : ℝ) x) free (normalize hL r u₁)
    (normalize_isReal hL r u₁ hr₁) (normalize_isWeaklySolenoidal hL r u₁ hd₁)
    T (ε / (L ^ 2 * PeriodRealWeights.upper L r)) hT (div_pos hε hK)
  have hE : PeriodControl.space hL (PhysicalActuatorCoefficients.physicalSpan g) =
      PeriodControlFamilies.physicalSpan G := PeriodControl.space_span hL g
  let W := (PeriodRoughTrajectories.trajectoryRescale hL w).relabel
    hE.le (rescale_normalize hL ((0 : ℕ) : ℝ) x) rfl
  refine ⟨PeriodRealSobolev.rescale hL r y, W, c, hc, ?_, ?_, ?_⟩
  · intro t
    exact PeriodRoughTrajectories.trajectoryRescale_coefficients hL w g c hrec t
  · intro t p hp
    exact PeriodControl.rescale_zero_outside hL (w.force t) (houtside t) p hp
  · calc
      volumeNorm hL r hr (PeriodRealSobolev.rescale hL r y - u₁) ≤
          (L ^ 2 * PeriodRealWeights.upper L r) * ‖y - normalize hL r u₁‖ :=
        endpoint_error_le hL r hr y u₁
      _ < (L ^ 2 * PeriodRealWeights.upper L r) *
          (ε / (L ^ 2 * PeriodRealWeights.upper L r)) := mul_lt_mul_of_pos_left hclose hK
      _ = ε := mul_div_cancel₀ _ hK.ne'

end FlowAnalysis.PeriodRoughControlFamilies
