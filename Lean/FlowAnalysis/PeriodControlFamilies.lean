module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodControl
public import FlowAnalysis.LowerOrderControlFamilies

@[expose] public section

/-!
# Fixed localized physical controls on every positive-period square torus

The physical profiles are chosen from the period and the open control
region before the viscosity, endpoint data, time or error. Their forces
are localized on the actual quotient torus before Leray projection.
The output is an actual period-L physical trajectory with the prescribed
time interval and with error in the physical Fourier H^m norm whose
frequencies are `2π k/L`.

Seven profiles act on an exact physical mean leaf; nine permit arbitrary
endpoint means. Standard evolution inputs are explicitly those of the
unit equation at viscosity `ν/L²`. The time-preserving change of period
constructs the period-L trajectory from these inputs, with no additional
existence hypothesis. Every natural target order is allowed; the standard
endpoint-map input is used at the explicit order `max(4,m)`.
-/

noncomputable section

namespace FlowAnalysis.PeriodControlFamilies

open Set PeriodGeometry PeriodFourier PeriodDifferential PeriodControl TorusSobolev
open PhysicalStress PhysicalActuatorCoefficients

abbrev Plane := ℝ × ℝ

def physicalSpan {L : ℝ} {N : ℕ} (g : Fin N → PeriodGeometry.Field L) :
    Submodule ℝ (PeriodGeometry.Field L) := Submodule.span ℝ (Set.range g)

theorem physicalSpan_finiteDimensional {L : ℝ} {N : ℕ}
    (g : Fin N → PeriodGeometry.Field L) : FiniteDimensional ℝ (physicalSpan g) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range g)

theorem physicalSpan_finrank_le {L : ℝ} {N : ℕ}
    (g : Fin N → PeriodGeometry.Field L) : Module.finrank ℝ (physicalSpan g) ≤ N := by
  classical
  apply (finrank_span_le_card (Set.range g)).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le g

private theorem scaled_support {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (g : RealSmoothSobolev.SmoothField)
    (hg : tsupport (PhysicalMean.quotient g (RealSmoothSobolev.smooth _)
      (RealSmoothSobolev.periodic _)) ⊆ (torusScale hL) ⁻¹' ω) :
    tsupport (PeriodGeometry.quotient hL (rescale hL g)) ⊆ ω := by
  apply (quotient_support_rescale hL g (isClosed_tsupport _) (Subset.refl _)).trans
  rintro q ⟨p, hp, rfl⟩
  exact hg hp

/-- The seven physical profiles are fixed before every later PDE parameter. -/
theorem exists_seven_family {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 7 → PeriodGeometry.Field L,
      (∀ i, tsupport (PeriodGeometry.quotient hL (g i)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 7 ∧
      (∀ i p, divergence (g i : Plane → Plane) p = 0) ∧
      (∀ i, PeriodFourier.physicalMean hL (g i) = 0) ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData (ν / L ^ 2))
        (_D : SmoothForcedEvolution.Data (ν / L ^ 2)) (m : ℕ), 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((max 4 m : ℕ) : ℝ) → Sobolev ((max 4 m : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (max 4 m) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (max 4 m),
            ContinuousAt (fun p : ℝ × Sobolev ((max 4 m : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (u₀ u₁ : PeriodGeometry.Field L),
            (∀ p, divergence (u₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (u₁ : Plane → Plane) p = 0) →
            PeriodFourier.physicalMean hL u₁ = PeriodFourier.physicalMean hL u₀ →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev (m : ℝ),
                ∃ w : PeriodControl.Trajectory hL m ν (physicalSpan g) T
                    (PeriodFourier.realize hL m u₀) y,
                  ∃ c : ℝ → Fin 7 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, PeriodGeometry.toTorus L p ∉ ω →
                        (w.force t : Plane → Plane) p = 0) ∧
                      (∀ t, PeriodFourier.physicalMean hL (w.force t) = 0) ∧
                      PeriodSobolevNorm.norm hL m (w.state T - u₁) < ε := by
  have hopen : IsOpen ((torusScale hL) ⁻¹' ω) := hω.preimage (torusScale hL).continuous
  have hnonempty : ((torusScale hL) ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨(torusScale hL).symm q, by simpa only [mem_preimage,
      (torusScale hL).apply_symm_apply] using hq⟩
  obtain ⟨g, hg, _, _, hdiv, hmean, hcontrol⟩ :=
    LowerOrderControlFamilies.exists_seven_family hopen hnonempty
  let G : Fin 7 → PeriodGeometry.Field L := fun i => rescale hL (g i)
  refine ⟨G, fun i => scaled_support hL (g i) (hg i), physicalSpan_finiteDimensional G,
    physicalSpan_finrank_le G, ?_, ?_, ?_⟩
  · intro i p
    rw [show G i = rescale hL (g i) from rfl, divergence_rescale]
    exact hdiv i _
  · intro i
    rw [show G i = rescale hL (g i) from rfl, physicalMean_rescale, hmean i, smul_zero]
  · intro ν C D m hν Φ hΦ hcontinuous hjoint u₀ u₁ h₀ h₁ hsame T ε hT hε
    have hK : 0 < PeriodSobolevNorm.upper L m * L :=
      mul_pos (PeriodSobolevNorm.upper_pos L m) hL
    have hε' : 0 < ε / (PeriodSobolevNorm.upper L m * L) := div_pos hε hK
    obtain ⟨y, w, c, hc, hrec, houtside, hforceMean, hclose⟩ := hcontrol
      (ν / L ^ 2) C D m (div_nonneg hν (sq_nonneg L)) Φ hΦ hcontinuous hjoint
      ((rescale hL).symm u₀) ((rescale hL).symm u₁)
      (fun p => (divergence_normalize hL u₀ p).trans (h₀ _))
      (fun p => (divergence_normalize hL u₁ p).trans (h₁ _))
      (mean_normalize_eq hL u₁ u₀ hsame)
      T (ε / (PeriodSobolevNorm.upper L m * L)) hT hε'
    have hE : space hL (PhysicalActuatorCoefficients.physicalSpan g) = physicalSpan G :=
      space_span hL g
    have hinit : L • RealSmoothSobolev.realize m ((rescale hL).symm u₀) =
        PeriodFourier.realize hL m u₀ := by
      rw [← realize_rescale, (rescale hL).apply_symm_apply]
    let W := (trajectoryRescale hL w).relabel hE.le hinit rfl
    refine ⟨L • y, W, c, hc, ?_, ?_, ?_, ?_⟩
    · intro t
      exact trajectoryRescale_reconstruction hL w g c hrec t
    · intro t p hp
      exact rescale_zero_outside hL (w.force t) (houtside t) p hp
    · intro t
      change PeriodFourier.physicalMean hL (rescale hL (w.force t)) = 0
      rw [physicalMean_rescale, hforceMean t, smul_zero]
    · calc
        PeriodSobolevNorm.norm hL m (W.state T - u₁) ≤
            PeriodSobolevNorm.upper L m * L *
              ‖y - RealSmoothSobolev.realize m ((rescale hL).symm u₁)‖ :=
          trajectoryRescale_endpoint_error_le hL w u₁
        _ < (PeriodSobolevNorm.upper L m * L) *
            (ε / (PeriodSobolevNorm.upper L m * L)) := mul_lt_mul_of_pos_left hclose hK
        _ = ε := mul_div_cancel₀ _ hK.ne'

/-- Nine fixed physical profiles allow arbitrary endpoint means. -/
theorem exists_nine_family {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ g : Fin 9 → PeriodGeometry.Field L,
      (∀ i, tsupport (PeriodGeometry.quotient hL (g i)) ⊆ ω) ∧
      FiniteDimensional ℝ (physicalSpan g) ∧
      Module.finrank ℝ (physicalSpan g) ≤ 9 ∧
      ∀ (ν : ℝ) (C : DirectPhysicalAvailability.ConstantForceData (ν / L ^ 2))
        (_D : SmoothForcedEvolution.Data (ν / L ^ 2)) (m : ℕ), 0 ≤ ν →
        ∀ (Φ : ℝ → Sobolev ((max 4 m : ℕ) : ℝ) → Sobolev ((max 4 m : ℕ) : ℝ)),
          SmoothFreeEvolution.EndpointCompatible C.toFreeData (max 4 m) Φ →
          (∀ t : ℝ, 0 ≤ t → Continuous (Φ t)) →
          (∀ x ∈ PhysicalPhaseSpace.smoothStates (max 4 m),
            ContinuousAt (fun p : ℝ × Sobolev ((max 4 m : ℕ) : ℝ) => Φ p.1 p.2) (0, x)) →
          ∀ (u₀ u₁ : PeriodGeometry.Field L),
            (∀ p, divergence (u₀ : Plane → Plane) p = 0) →
            (∀ p, divergence (u₁ : Plane → Plane) p = 0) →
            ∀ (T ε : ℝ), 0 < T → 0 < ε →
              ∃ y : Sobolev (m : ℝ),
                ∃ w : PeriodControl.Trajectory hL m ν (physicalSpan g) T
                    (PeriodFourier.realize hL m u₀) y,
                  ∃ c : ℝ → Fin 9 → ℝ,
                    IsAdmissible T w.switches c ∧
                      (∀ t, w.force t = ∑ i, c t i • g i) ∧
                      (∀ t p, PeriodGeometry.toTorus L p ∉ ω →
                        (w.force t : Plane → Plane) p = 0) ∧
                      PeriodSobolevNorm.norm hL m (w.state T - u₁) < ε := by
  have hopen : IsOpen ((torusScale hL) ⁻¹' ω) := hω.preimage (torusScale hL).continuous
  have hnonempty : ((torusScale hL) ⁻¹' ω).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨(torusScale hL).symm q, by simpa only [mem_preimage,
      (torusScale hL).apply_symm_apply] using hq⟩
  obtain ⟨g, hg, _, _, hcontrol⟩ := LowerOrderControlFamilies.exists_nine_family hopen hnonempty
  let G : Fin 9 → PeriodGeometry.Field L := fun i => rescale hL (g i)
  refine ⟨G, fun i => scaled_support hL (g i) (hg i), physicalSpan_finiteDimensional G,
    physicalSpan_finrank_le G, ?_⟩
  intro ν C D m hν Φ hΦ hcontinuous hjoint u₀ u₁ h₀ h₁ T ε hT hε
  have hK : 0 < PeriodSobolevNorm.upper L m * L :=
    mul_pos (PeriodSobolevNorm.upper_pos L m) hL
  have hε' : 0 < ε / (PeriodSobolevNorm.upper L m * L) := div_pos hε hK
  obtain ⟨y, w, c, hc, hrec, houtside, hclose⟩ := hcontrol
    (ν / L ^ 2) C D m (div_nonneg hν (sq_nonneg L)) Φ hΦ hcontinuous hjoint
    ((rescale hL).symm u₀) ((rescale hL).symm u₁)
    (fun p => (divergence_normalize hL u₀ p).trans (h₀ _))
    (fun p => (divergence_normalize hL u₁ p).trans (h₁ _))
    T (ε / (PeriodSobolevNorm.upper L m * L)) hT hε'
  have hE : space hL (PhysicalActuatorCoefficients.physicalSpan g) = physicalSpan G :=
    space_span hL g
  have hinit : L • RealSmoothSobolev.realize m ((rescale hL).symm u₀) =
      PeriodFourier.realize hL m u₀ := by
    rw [← realize_rescale, (rescale hL).apply_symm_apply]
  let W := (trajectoryRescale hL w).relabel hE.le hinit rfl
  refine ⟨L • y, W, c, hc, ?_, ?_, ?_⟩
  · intro t
    exact trajectoryRescale_reconstruction hL w g c hrec t
  · intro t p hp
    exact rescale_zero_outside hL (w.force t) (houtside t) p hp
  · calc
      PeriodSobolevNorm.norm hL m (W.state T - u₁) ≤
          PeriodSobolevNorm.upper L m * L *
            ‖y - RealSmoothSobolev.realize m ((rescale hL).symm u₁)‖ :=
        trajectoryRescale_endpoint_error_le hL w u₁
      _ < (PeriodSobolevNorm.upper L m * L) *
          (ε / (PeriodSobolevNorm.upper L m * L)) := mul_lt_mul_of_pos_left hclose hK
      _ = ε := mul_div_cancel₀ _ hK.ne'

end FlowAnalysis.PeriodControlFamilies
