module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DirectObservations
public import ControlFoundations.WeakControl
public import ControlFoundations.PhysicalMatching

/-!
# Simultaneous observations of the controls and the mean

Each actuator has zero mean. Thus a vector in the sum of the two
actuator directions and the constants which annihilates both actuators
is necessarily constant.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DirectCorrection

open Set Registry

theorem profile_pairing_constant {g : Fin 2 → C(Torus,Plane)}
    {ω : Set Torus} (hg : Profiles ω g) {c : L2} (hc : c ∈ WeakControl.constants) :
    ∀ i, pairing (toL2 (g i)) c = 0 := by
  intro i
  have hle : WeakControl.constants ≤ (Momentum.observation (toL2 (g i))).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Momentum.profile_observation_zero hg j i
  exact hle hc

/-- For observations in the span of the actuators and the two mean
coordinates, all unresponsive tests are conserved quantities. -/
theorem annihilator_of_le_sup (E : Submodule ℝ L2) (g : Fin 2 → C(Torus,Plane))
    {ω : Set Torus} (hg : Profiles ω g)
    (hE : E ≤ Submodule.span ℝ (Set.range fun i => toL2 (g i)) ⊔ WeakControl.constants) :
    ∀ e ∈ E, (∀ i, pairing (toL2 (g i)) e = 0) → e ∈ WeakControl.constants := by
  intro e he hz
  obtain ⟨u,hu,c,hc,rfl⟩ := Submodule.mem_sup.mp (hE he)
  have hconst := profile_pairing_constant hg hc
  have hu0 : u = 0 := by
    refine separating_of_le_span _ g le_rfl u hu ?_
    intro i
    have ha : pairing (toL2 (g i)) (u+c) =
        pairing (toL2 (g i)) u + pairing (toL2 (g i)) c :=
      map_add (Momentum.observation (toL2 (g i))) u c
    simpa only [ha,hconst,add_zero] using hz i
  rwa [hu0,zero_add]

/-- The two momentum tests are independent in the L² quotient. -/
theorem constants_dimension : Module.finrank ℝ WeakControl.constants = 2 := by
  let c := fun i => toL2 (Momentum.constantField (direction i))
  have ortho : ∀ i j, pairing (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    unfold c
    rw [Momentum.pairing_coordinate,Momentum.mean_toL2]
    fin_cases i <;> fin_cases j <;> simp [component,direction]
  have hi : LinearIndependent ℝ c := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro h
      have hz := ortho 1 1
      rw [h] at hz
      simp [pairing] at hz
    · intro b h
      have hz := ortho 0 0
      conv_lhs at hz => lhs; rw [← h]
      rw [Momentum.pairing_smul_left,ortho] at hz
      simp at hz
  exact (finrank_span_eq_card hi).trans (Fintype.card_fin 2)

/-- Two independent zero-mean profiles enlarge the space of conserved
tests to a four-dimensional space of observations. -/
theorem sup_dimension {g : Fin 2 → C(Torus,Plane)}
    {ω : Set Torus} (hg : Profiles ω g)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => toL2 (g i))) = 2) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => toL2 (g i)) ⊔
      WeakControl.constants : Submodule ℝ L2) = 4 := by
  let S := Submodule.span ℝ (Set.range fun i => toL2 (g i))
  have h : S ⊓ WeakControl.constants = ⊥ := by
    apply eq_bot_iff.mpr
    intro e he
    exact (Submodule.mem_bot ℝ).mpr
      (separating_of_le_span S g le_rfl e he.1 (profile_pairing_constant hg he.2))
  have : FiniteDimensional ℝ WeakControl.constants :=
    Module.finite_of_finrank_pos (by rw [constants_dimension]; decide)
  have : FiniteDimensional ℝ S :=
    Module.finite_of_finrank_pos (by unfold S; rw [hdim]; decide)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq S WeakControl.constants
  change Module.finrank ℝ S = 2 at hdim
  rw [h,finrank_bot,add_zero,hdim,constants_dimension] at hr
  exact hr

open FlowAnalysis RealSmoothSobolev PhysicalObservations

/-- The passage to L² classes after the change of spatial scale preserves
independence of the two actuators. -/
theorem representative_dimension (g : Fin 2 → SmoothField)
    (hdim : Module.finrank ℝ (PhysicalActuatorCoefficients.physicalSpan g) = 2) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      toL2 (representativeField (g i)))) = 2 := by
  let F : SmoothField →ₗ[ℝ] L2 := (realization 0).toLinearMap.comp (realize 0)
  have hF : ∀ v, F v = physical v := realization_realize 0
  have hinj : Function.Injective F := by
    intro u v h
    rw [hF,hF] at h
    apply RealOrderPhysicalTrajectories.realizeReal_injective 0
    rw [← unitState_physical, ← unitState_physical, h]
  have hli : LinearIndependent ℝ g := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    exact hdim.symm
  have hcomp : (fun i => toL2 (representativeField (g i))) = F ∘ g := by
    funext i
    rw [Function.comp_apply,hF,toL2_representativeField]
  rw [hcomp]
  exact (finrank_span_eq_card (hli.map' F (LinearMap.ker_eq_bot.mpr hinj))).trans
    (Fintype.card_fin 2)

end ControlFoundations.DirectCorrection
