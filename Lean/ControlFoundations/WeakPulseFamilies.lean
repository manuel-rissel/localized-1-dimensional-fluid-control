module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PulseFamilies
public import ControlFoundations.PhysicalMatching
public import ControlFoundations.WeakControl
public import ControlFoundations.DirectObservations

/-!
# Endpoint families for energy data

The parameter family uses a common unforced initial interval. The change
of period acts linearly on the terminal velocity and the actuator
increments. The control, weak equation and energy balance below are those
of the periodic energy formulation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PulseFamilies

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalObservations MainTheoremInterfaces PeriodRoughControlFamilies
open Registry EnergyClass

attribute [local irreducible] TorusSobolev.HasOrder

/-- The physical velocity corresponding to a coefficient increment p
after changing period. -/
theorem realization_increment (r : ℕ) (g : Fin 2 → SmoothField) (p : Amplitude) :
    realization r (increment r g p) =
      DirectCorrection.synthesis (fun i => representativeField (g i)) p := by
  rw [increment_apply,DirectCorrection.synthesis_apply]
  simp only [map_sum,map_smul,realization_realize,toL2_representativeField]

theorem profiles_of_pair {ω : Set Torus} (g : Fin 2 → SmoothField)
    (hs : ∀ i, tsupport (PhysicalMean.quotient (g i) (smooth _) (periodic _)) ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω)
    (hd : ∀ i, g i ∈ solenoidalFields)
    (hm : ∀ i, PhysicalMean.physicalMean (g i) = 0) :
    Registry.Profiles ω (fun i => representativeField (g i)) := by
  refine ⟨?_,?_,fun _ => HasCompactSupport.of_compactSpace _,?_,?_⟩
  · intro i
    rw [IsSmooth,lift_representativeField]
    exact PeriodGeometry.smooth _
  · intro i
    apply (PeriodGeometry.quotient_support_rescale period_pos (g i)
      (isClosed_tsupport _) (Subset.refl _)).trans
    rintro q ⟨p,hp,rfl⟩
    exact hs i hp
  · intro i p
    rw [lift_representativeField]
    change PhysicalStress.divergence (PeriodGeometry.rescale period_pos (g i)) p = 0
    rw [PeriodDifferential.divergence_rescale]
    exact hd i _
  · intro i
    change PeriodFourier.physicalMean period_pos (PeriodGeometry.rescale period_pos (g i)) = 0
    rw [PeriodFourier.physicalMean_rescale,hm i,smul_zero]

/-- Set of normalized terminal velocities of actual weak solutions. -/
def endpoints (G : Fin 2 → C(Torus,Registry.Plane)) (ν T : ℝ)
    (r : ℕ) (u₀ : L2) : Set (Sobolev (r : ℝ)) :=
  {y | ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧
    ∃ u : ℝ → L2, Solution ν T u₀ (totalForce 0 G c) u ∧ u T = realization r y}

variable {g : Fin 2 → SmoothField} {ν T : ℝ}

set_option maxHeartbeats 1000000 in
theorem of_rough_trajectory (hν : 0 < ν) (hT : 0 < T) {r : ℕ} {u₀ : L2}
    {y : Sobolev (r : ℝ)}
    (w : RoughPhysicalTrajectories.Trajectory (r : ℝ) (ν / period^2)
      (PhysicalActuatorCoefficients.physicalSpan g) T
      (PeriodRealSobolev.normalize period_pos ((0 : ℕ) : ℝ) (initialL2 period_pos u₀)) y)
    (c : ℝ → Amplitude) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 T)
    (hf : ∀ t, w.force t = ∑ i, c t i • g i) :
    y ∈ endpoints (fun i => representativeField (g i)) ν T r u₀ := by
  let G i := PeriodGeometry.rescale period_pos (g i)
  have hE : PeriodControl.space period_pos (PhysicalActuatorCoefficients.physicalSpan g) =
      PeriodControlFamilies.physicalSpan G := PeriodControl.space_span period_pos g
  let W := (PeriodRoughTrajectories.trajectoryRescale period_pos w).relabel
    hE.le (PeriodRealSobolev.rescale_normalize period_pos ((0 : ℕ) : ℝ)
      (initialL2 period_pos u₀)) rfl
  have he : force W = totalForce 0 (fun i => representativeField (g i)) (fun i t => c t i) := by
    funext t
    have hf' : W.force t = ∑ i, c t i • G i :=
      PeriodRoughTrajectories.trajectoryRescale_coefficients period_pos w g c hf t
    rw [force,hf']
    exact WeakControl.force_eq G c t
  refine ⟨_,SmoothObservables.admissible hc hs,state W,?_,?_⟩
  · rw [← he]
    exact WeakTest.solution W hν
  · exact (state_eq W hT).trans
      ((PeriodRealSobolev.realize_underlying period_pos (r : ℝ) (W.smoothState T)).symm.trans
      (congrArg Subtype.val W.terminal))

set_option maxHeartbeats 800000 in
theorem after_regularization (hν : 0 < ν) {τ S : ℝ} (hτ : 0 < τ) (hS : 0 < S)
    {r : ℕ} {u₀ : L2} {y : Sobolev (r : ℝ)}
    (free : RoughPhysicalTrajectories.RegularizingFreeCurve (ν / period ^ 2)
      (PeriodRealSobolev.normalize period_pos ((0 : ℕ) : ℝ) (initialL2 period_pos u₀)))
    (hy : y ∈ attainable g (ν / period^2) S r (free.smoothState τ)) :
    y ∈ endpoints (fun i => representativeField (g i)) ν (τ+S) r u₀ := by
  obtain ⟨w,c,hc,hcd,hcs,hcf⟩ := hy
  let z := RealOrderPhysicalTrajectories.ofNat (Nat.cast_nonneg r) le_rfl w
  let a : RealOrderPhysicalTrajectories.Trajectory (r : ℝ) (ν / period^2)
      (PhysicalActuatorCoefficients.physicalSpan g) S
      (RealOrderPhysicalTrajectories.realizeReal (r : ℝ) (free.smoothState τ)) y :=
    { z with initial := z.initial.trans (RealOrderPhysicalTrajectories.lower_realize _ _ _ _)
             terminal := z.terminal.trans (PhysicalSobolevLowering.lower_refl _ _) }
  obtain ⟨_,hrec⟩ := RoughPhysicalTrajectories.prepend_coefficients g free hτ a c hc hcf
  obtain ⟨hd,hs⟩ := SmoothDelay.shift hτ.le hcd hcs
  exact of_rough_trajectory hν (add_pos hτ hS) (RoughPhysicalTrajectories.prepend free hτ a)
    _ hd hs hrec

set_option maxHeartbeats 900000 in
/-- Uniform endpoint approximation on arbitrary compact parameter spaces,
for an arbitrary finite-energy initial state and a target in Hʳ. -/
theorem weak_family {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (ha : Approximation g) (hg : ∀ i, g i ∈ solenoidalFields)
    (hν : 0 < ν) (hT : 0 < T) (r : ℕ) (u₀ : L2) (hu : Velocity u₀)
    (z : PeriodRealSobolev.Space period_pos (r : ℝ)) (ht : Velocity z.val)
    (hm : mean z.val = mean u₀) (b : C(K,Amplitude)) (η : ℝ) (hη : 0 < η) :
    ∃ U : C(K,Sobolev (r : ℝ)),
      (∀ p, U p ∈ endpoints (fun i => representativeField (g i)) ν T r u₀) ∧
      (∀ p, ‖U p - (PeriodRealSobolev.normalize period_pos (r : ℝ) z +
        increment r g (b p))‖ < η) := by
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  have hhalf : 0 < T/2 := by positivity
  let D := ConstructedStandardEvolution.standardEvolution (ν / period^2) hν'
  let free := D.regularizingFree (normalizedInitial period_pos u₀ hu.1
    (weaklySolenoidal_period hu.2))
  let x := PeriodRealSobolev.normalize period_pos (r : ℝ) z
  have hm' : PeriodL2.mean period_pos z.val = PeriodL2.mean period_pos u₀ := by
    ext1 i
    exact congrFun hm i
  have hmean : TorusFourier.mean x.val =
      TorusFourier.mean (RealOrderPhysicalTrajectories.realizeReal (r : ℝ)
        (free.smoothState (T/2))).val := by
    rw [free.mean_smoothState _ hhalf]
    change TorusFourier.mean (PeriodRealSobolev.normalize period_pos (r : ℝ) z).val =
      TorusFourier.mean (PeriodRealSobolev.normalize period_pos ((0:ℕ) : ℝ)
        (initialL2 period_pos u₀)).val
    rw [mean_normalize,mean_normalize,hm']
    rfl
  obtain ⟨U,hU,he⟩ := continuous_family ha hg hν' hhalf r (free.smoothState (T/2))
    (free.divergence _ hhalf) x (normalize_isReal period_pos _ z ht.1)
    (normalize_isWeaklySolenoidal period_pos _ z (weaklySolenoidal_period ht.2)) hmean b η hη
  refine ⟨U,?_,he⟩
  intro p
  have h := after_regularization (u₀ := u₀) (r := r) hν hhalf hhalf free (hU p)
  rwa [add_halves] at h

end ControlFoundations.PulseFamilies
