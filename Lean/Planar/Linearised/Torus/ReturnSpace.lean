module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.VelocitySpace
public import ControlFoundations.SmoothTargetReduction
public import ControlFoundations.ForceProjection

/-! # Unit-period returns and the physical velocity graph

The amplitude factor in the real Sobolev rescaling applies to the
velocity. After the spatial rescaling the resulting field has exactly
the physical curl recorded in the graph. Approximation at fixed mean
shows that all graph states occur, including nonsmooth H¹ data.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff realization realization_realize
  representativeField toL2_representativeField lift_representativeField)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 950000

abbrev UnitPhase := ↥(strong 1).topologicalClosure

instance : CompleteSpace UnitPhase := by
  let _ := TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg (1:ℕ) (α := ℝ))
  exact (strong 1).isClosed_topologicalClosure.completeSpace_coe

theorem phase_mem (u : SmoothField) (hu : u ∈ solenoidalFields) (hm : physicalMean u = 0) :
    realize 1 u ∈ (strong 1).topologicalClosure :=
  (strong 1).le_topologicalClosure ((mem_strong_iff 1 _).mpr ⟨u,hu,hm,rfl⟩)

private theorem smooth_velocity (u : SmoothField) (hu : u ∈ solenoidalFields) :
    Velocity (PhysicalObservations.physical u) := by
  rw [← toL2_representativeField]
  apply SmoothTargetReduction.smooth_velocity
  · rw [IsSmooth,lift_representativeField]
    exact PeriodGeometry.smooth _
  · intro x
    rw [lift_representativeField]
    change PhysicalStress.divergence (PeriodGeometry.rescale period_pos u) x = 0
    rw [PeriodDifferential.divergence_rescale]
    exact hu _

theorem phase_velocity (x : UnitPhase) : Velocity (realization 1 x.val) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x.val ∈ closure (strong 1 : Set (TorusSobolev.Sobolev _)) from x.property)
  have hv (n : ℕ) : Velocity (realization 1 (u n)) := by
    obtain ⟨v,hv,_,he⟩ := (mem_strong_iff 1 _).mp (hu n)
    rw [← he,realization_realize]
    exact smooth_velocity v hv
  have hl := ((realization 1).continuous.tendsto _).comp ht
  constructor
  · apply (PeriodL2.isReal_pullback_iff period_pos _).mp
    apply RealSobolevReality.isClosed_isReal.mem_of_tendsto
      (((PeriodL2.pullback period_pos).continuous.tendsto _).comp hl)
    exact Eventually.of_forall fun n =>
      (PeriodL2.isReal_pullback_iff period_pos _).mpr (hv n).1
  · apply (ForceProjection.project_iff _).mp
    exact (isClosed_eq ForceProjection.project.continuous continuous_id).mem_of_tendsto hl
      (Eventually.of_forall fun n => (ForceProjection.project_iff _).mpr (hv n).2)

theorem phase_mean (x : UnitPhase) : mean (realization 1 x.val) = 0 := by
  have hr : realization 1 x.val ∈ PhysicalObservations.variations := by
    apply (closure_mono ?_) (mem_closure_image (realization 1).continuous.continuousAt
      (show x.val ∈ closure (strong 1 : Set (TorusSobolev.Sobolev _)) from x.property))
    rintro _ ⟨w,hw,rfl⟩
    exact PhysicalObservations.realization_regular 1 w hw
  have h : PhysicalObservations.meanMap (realization 1 x.val) = 0 :=
    PhysicalObservations.variations_le_kernel hr
  rw [PhysicalObservations.meanMap_apply] at h
  exact funext fun i => congrArg (fun p : FourierLeray.Coefficient => p i) h

theorem graph_range (x : UnitPhase) : ∃! y : H1.State, H1.field y = realization 1 x.val :=
  (H1.range_iff _).mpr ⟨phase_velocity x,phase_mean x,
    SobolevNorm.memHs 1 (PeriodRealSobolev.rescale period_pos _ x.val)⟩

theorem phase_range (y : H1.State) : ∃ x : UnitPhase, realization 1 x.val = H1.field y := by
  obtain ⟨hv,hm,hs⟩ := H1.physical y
  obtain ⟨u,hu⟩ := (SobolevNorm.memHs_iff 1 _).mp hs
  rw [← hu] at hv hm ⊢
  have hz : PhysicalObservations.physical 0 = 0 := by
    rw [← realization_realize 1,map_zero,map_zero]
  have he : mean u.val = mean (PhysicalObservations.physical 0) := by
    rw [hm,hz]
    have h0 := PhysicalObservations.meanMap.map_zero
    rw [PhysicalObservations.meanMap_apply] at h0
    exact funext fun i => congrArg (fun p : FourierLeray.Coefficient => p i) h0.symm
  have hr := SobolevObservations.target_sub_mem (r := 1) (u := u)
    hv 0 solenoidalFields.zero_mem he
  rw [map_zero,sub_zero] at hr
  let N := PeriodRealSobolev.normalize period_pos ((1:ℕ) : ℝ)
  have hn : N u ∈ (strong 1).topologicalClosure := by
    apply (closure_mono ?_) (mem_closure_image N.continuous.continuousAt
      (show u ∈ closure (SobolevObservations.regular 1 : Set (SobolevObservations.H 1)) from hr))
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    change PeriodRealSobolev.normalize period_pos _ (PeriodRealSobolev.rescale period_pos _ w) ∈ _
    rw [PeriodRealSobolev.normalize_rescale]
    exact hw
  exact ⟨⟨N u,hn⟩,congrArg Subtype.val (PeriodRealSobolev.rescale_normalize period_pos _ u)⟩

theorem phase_injective : Function.Injective (realization 1) := by
  intro x y h
  have he : PeriodRealSobolev.rescale period_pos _ x = PeriodRealSobolev.rescale period_pos _ y :=
    Subtype.ext h
  have hh := congrArg (PeriodRealSobolev.normalize period_pos _) he
  rwa [PeriodRealSobolev.normalize_rescale,PeriodRealSobolev.normalize_rescale] at hh

theorem phase_norm (x : UnitPhase) :
    hsNorm 1 (realization 1 x.val) = period * (period * ‖x‖) :=
  (SobolevObservations.hsNorm_eq 1 (PeriodRealSobolev.rescale period_pos _ x.val)).trans
    (congrArg (period * ·) (PeriodRealSobolev.norm_rescale period_pos _ x.val))

private theorem map_exists :
    ∃ T : UnitPhase →L[ℝ] H1.State, ∀ x, H1.field (T x) = realization 1 x.val := by
  choose f hf using fun x => (graph_range x).exists
  let L : UnitPhase →ₗ[ℝ] H1.State := {
    toFun := f
    map_add' := fun x y => H1.field_injective (by
      rw [hf,map_add,hf,hf,Submodule.coe_add,map_add])
    map_smul' := fun c x => H1.field_injective (by
      rw [hf,RingHom.id_apply,map_smul,hf,Submodule.coe_smul_of_tower,map_smul]) }
  refine ⟨L.mkContinuous period ?_,hf⟩
  intro x
  apply (mul_le_mul_iff_right₀ period_pos).mp
  have hb := (H1.norm_equivalence (f x)).1
  rw [hf,phase_norm] at hb
  exact hb

private theorem map_bijective (T : UnitPhase →L[ℝ] H1.State)
    (h : ∀ x, H1.field (T x) = realization 1 x.val) : Function.Bijective T := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply phase_injective
    rw [← h,← h,he]
  · intro y
    obtain ⟨x,hx⟩ := phase_range y
    exact ⟨x,H1.field_injective ((h x).trans hx)⟩

theorem coordinates_exists :
    ∃ T : UnitPhase ≃L[ℝ] H1.State, ∀ x, H1.field (T x) = realization 1 x.val := by
  obtain ⟨T,hT⟩ := map_exists
  have hb := map_bijective T hT
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2),hT⟩

/-- Change of space for the full phase, including all H¹ limits of the
smooth real solenoidal mean-zero velocities. -/
def coordinates : UnitPhase ≃L[ℝ] H1.State := coordinates_exists.choose

theorem coordinates_field (x : UnitPhase) :
    H1.field (coordinates x) = realization 1 x.val :=
  coordinates_exists.choose_spec x

theorem coordinates_smooth (u : SmoothField) (x : UnitPhase) (hx : x.val = realize 1 u) :
    H1.field (coordinates x) = toL2 (representativeField u) := by
  rw [coordinates_field,hx,realization_realize,toL2_representativeField]

end Planar.Linearised.Periodic.Return
