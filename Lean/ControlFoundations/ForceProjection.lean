module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PhysicalApproximation
public import ControlFoundations.WeakTest
public import ControlFoundations.ForceBochner

/-!
# Removing pressure forces in the periodic formulation

The real spatial Leray projector is transported to the torus of period
2π by the unitary pullback. We prove that it contracts every required
Sobolev norm and preserves the measurability and integrability conditions
on the prescribed force. The momentum and power identities are invariant
under replacement by a force with the same projection almost everywhere.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceProjection

open Set MeasureTheory FlowAnalysis Registry PeriodRealSobolev
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

/-- Leray projection on the actual physical L² classes. -/
def project : L2 →L[ℂ] L2 :=
  (PeriodL2.pullback period_pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (TorusFourier.leray.comp
      (PeriodL2.pullback period_pos).toContinuousLinearEquiv.toContinuousLinearMap)

theorem pullback_project (u : L2) :
    PeriodL2.pullback period_pos (project u) =
      TorusFourier.leray (PeriodL2.pullback period_pos u) :=
  (PeriodL2.pullback period_pos).apply_symm_apply _

theorem project_idempotent (u : L2) : project (project u) = project u := by
  apply (PeriodL2.pullback period_pos).injective
  rw [pullback_project, pullback_project, TorusFourier.leray_idempotent]

theorem project_mean (u : L2) : mean (project u) = mean u := by
  have h : PeriodL2.mean period_pos (project u) = PeriodL2.mean period_pos u := by
    erw [PeriodL2.mean_pullback period_pos (project u), PeriodL2.mean_pullback period_pos u, pullback_project,
      TorusFourier.leray_preserves_mean]
  funext i
  exact congrArg (fun v : FourierLeray.Coefficient => v i) h

theorem project_real {u : L2} (hu : IsReal u) : IsReal (project u) := by
  apply (PeriodL2.isReal_pullback_iff period_pos _).mp
  rw [pullback_project]
  exact TorusReal.leray_preserves_real ((PeriodL2.isReal_pullback_iff period_pos _).mpr hu)

theorem project_iff (u : L2) : project u = u ↔ IsWeaklySolenoidal u := by
  erw [← (PeriodL2.pullback period_pos).injective.eq_iff, pullback_project,
    ← PeriodWeakDivergence.isWeaklySolenoidal_iff_leray_pullback]
  exact ⟨EnergyClass.registry_solenoidal, PhysicalObservations.weaklySolenoidal_period⟩

theorem project_velocity {u : L2} (hu : IsReal u) : Velocity (project u) :=
  ⟨project_real hu, (project_iff _).mp (project_idempotent u)⟩

theorem pairing_project (u v : L2) (hv : IsWeaklySolenoidal v) :
    pairing (project u) v = pairing u v := by
  have he := (PeriodWeakDivergence.isWeaklySolenoidal_iff_leray_pullback period_pos v).mp
    (PhysicalObservations.weaklySolenoidal_period hv)
  erw [pairing, pairing, ← (PeriodL2.pullback period_pos).inner_map_map (project u) v,
    ← (PeriodL2.pullback period_pos).inner_map_map u v, pullback_project,
    TorusFourier.leray_self_adjoint, he]

/-- Orthogonality is with respect to all real weakly solenoidal velocities,
including constants. For real forces it detects precisely the kernel. -/
theorem kernel_iff {u : L2} (hu : IsReal u) :
    project u = 0 ↔ ∀ v, Velocity v → pairing u v = 0 := by
  constructor
  · intro h v hv
    rw [← pairing_project _ _ hv.2, h, pairing, inner_zero_left, Complex.zero_re]
  · intro h
    have hz := h _ (project_velocity hu)
    rw [← pairing_project _ _ (project_velocity hu).2] at hz
    have hs : ‖project u‖ ^ 2 = 0 :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (project u)).symm.trans hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)

theorem project_underlying (r : ℝ) (u : Space period_pos r) :
    (PeriodRoughTrajectories.projection period_pos r u).val = project u.val := by
  apply (PeriodL2.pullback period_pos).injective
  erw [pullback_project u.val]

theorem pairing_project_test (u : L2) (φ : C(Torus, Plane)) (hφ : IsSmooth φ)
    (hd : ∀ x, divergence (lift φ) x = 0) :
    pairing (project u) (toL2 φ) = pairing u (toL2 φ) := by
  let z : Space period_pos ((0 : ℕ) : ℝ) := ⟨u, by
    rw [Nat.cast_zero]
    exact (ofL2 period_pos u).property⟩
  have h := WeakTest.test_project (WeakTest.spatial φ hφ) hd z
  rw [WeakTest.test_eq, WeakTest.test_eq, project_underlying,
    ← WeakTest.toL2_spatial] at h
  exact h

/-- All orders are in the ordinary-volume norm. -/
theorem project_hs {r : ℕ} {u : L2} (hu : MemHs r u) :
    MemHs r (project u) ∧ hsNorm r (project u) ≤ hsNorm r u := by
  obtain ⟨w,rfl⟩ := (SobolevNorm.memHs_iff _ _).mp hu
  rw [← project_underlying]
  refine ⟨SobolevNorm.memHs _ _,?_⟩
  rw [ForceBochner.norm_eq,ForceBochner.norm_eq]
  apply mul_le_mul_of_nonneg_left _ period_pos.le
  rw [norm_eq_coordinate, norm_eq_coordinate, PeriodRoughTrajectories.coordinate_projection]
  exact TorusSobolev.projection_norm_le _ _

theorem project_memL2Hs {r : ℕ} {T : ℝ} {f : ℝ → L2} (hf : MemL2Hs r T f) :
    MemL2Hs r T (fun t => project (f t)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  refine ForceBochner.memL2Hs_iff.mpr ⟨_,hv.continuousLinearMap_comp
    (PeriodRoughTrajectories.projection period_pos (r : ℝ)),?_⟩
  filter_upwards [he] with t ht
  rw [project_underlying]
  exact congrArg project ht

theorem project_prescribed {r : ℕ} {T : ℝ} {f : ℝ → L2} (hf : PrescribedForce r T f) :
    PrescribedForce r T (fun t => project (f t)) := by
  refine ⟨project_memL2Hs hf.1,?_⟩
  filter_upwards [hf.2] with t ht
  exact project_real ht

variable {ν T : ℝ} {u₀ : L2} {u f g : ℝ → L2}

theorem integral_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : ℝ → X} (he : F =ᵐ[volume.restrict (Icc 0 T)] G)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, F s) = ∫ s in (0 : ℝ)..t, G s := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) he

/-- Equality of projected forces preserves the very same trajectory,
including its energy identity and all intermediate traces. -/
theorem solution_congr (he : ∀ᵐ t ∂volume.restrict (Icc 0 T), project (f t) = project (g t))
    (hu : Solution ν T u₀ f u) : Solution ν T u₀ g u := by
  have hp : (fun t => pairing (f t) (u t)) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => pairing (g t) (u t)) := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht hT
    have hv := (hu.solenoidal t hT).2
    rw [← pairing_project _ _ hv, ht, pairing_project _ _ hv]
  refine ⟨hu.initial, hu.continuous, hu.solenoidal, hu.energy_class, ?_,
    hu.dissipation_integrable, hu.power_integrable.congr hp, ?_⟩
  · intro φ hφ hd
    have ht : (fun t => testedRHS ν (u t) (f t) φ) =ᵐ[volume.restrict (Icc 0 T)]
        (fun t => testedRHS ν (u t) (g t) φ) := by
      filter_upwards [he] with t h
      rw [testedRHS, testedRHS, ← pairing_project_test _ _ hφ hd,
        h, pairing_project_test _ _ hφ hd]
    obtain ⟨hi,hm⟩ := hu.momentum φ hφ hd
    refine ⟨hi.congr ht,fun t hT => ?_⟩
    rw [← integral_congr ht hT]
    exact hm t hT
  · intro t ht
    rw [← integral_congr hp ht]
    exact hu.balance t ht

theorem control_congr (he : ∀ᵐ t ∂volume.restrict (Icc 0 T), project (f t) = project (g t))
    {A : Fin 2 → C(Torus, Plane)} {c : Fin 2 → ℝ → ℝ}
    (hu : Solution ν T u₀ (totalForce f A c) u) :
    Solution ν T u₀ (totalForce g A c) u := by
  refine solution_congr ?_ hu
  filter_upwards [he] with t ht
  rw [totalForce,totalForce,map_add,map_add,ht]

/-- The remaining forced problem can use divergence-free data. -/
def SolenoidalStatement (ω : Set Torus) : Prop :=
  ∃ A : Fin 2 → C(Torus, Plane), Profiles ω A ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f → (∀ t, IsWeaklySolenoidal (f t)) →
    ∀ u₀ target : L2, Velocity u₀ → Velocity target → MemHs r target →
    mean target = mean u₀ + (∫ t in (0 : ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E → (∀ e ∈ E, Velocity e) →
    ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧
      ∃ u : ℝ → L2, Solution ν T u₀ (totalForce f A c) u ∧
        Terminal r ε E (u T) target

theorem main_iff_solenoidal (ω : Set Torus) : PairControllability ω ↔ SolenoidalStatement ω := by
  constructor
  · rintro ⟨A,hA,h⟩
    exact ⟨A,hA,fun ν T hν hT r f hf _ => h ν T hν hT r f hf⟩
  · rintro ⟨A,hA,h⟩
    refine ⟨A,hA,?_⟩
    intro ν T hν hT r f hf x y hx hy hy' hm ε hε E hE hV
    have hm' : mean y = mean x + (∫ t in (0 : ℝ)..T, mean (project (f t))) := by
      simpa only [project_mean] using hm
    obtain ⟨c,hc,u,hu,hterminal⟩ := h ν T hν hT r (fun t => project (f t))
      (project_prescribed hf) (fun t => (project_iff _).mp (project_idempotent _))
      x y hx hy hy' hm' ε hε E hE hV
    refine ⟨c,hc,u,control_congr ?_ hu,hterminal⟩
    exact Filter.Eventually.of_forall fun _ => project_idempotent _

end ControlFoundations.ForceProjection
