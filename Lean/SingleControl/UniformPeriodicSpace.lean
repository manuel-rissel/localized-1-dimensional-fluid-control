module
public import SingleControl.UniformPeriodicCompact

/-! # Identification of the complete kinetic space with physical velocities -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

abbrev U0 := Sobolev ((0 : ℕ) : ℝ)
abbrev U1 := Sobolev ((1 : ℕ) : ℝ)

def view : X →L[ℝ] L2 := (realization 0).comp (phase 0).subtypeL

theorem norm_realization (x : U0) : ‖realization 0 x‖ = period * ‖x‖ := by
  have hz : ∀ y : PeriodRealSobolev.Space period_pos ((0 : ℕ) : ℝ), ‖y‖ = ‖y.val‖ := by
    rw [Nat.cast_zero]
    exact PeriodRealSobolev.norm_zero _
  rw [← PeriodRealSobolev.norm_rescale period_pos _,hz]
  rfl

theorem norm_view (x : X) : ‖view x‖ = period * ‖x‖ := norm_realization _

theorem dist_view (x y : X) : dist (view x) (view y) = period * dist x y := by
  change dist (realization 0 x.val) (realization 0 y.val) = period * dist x.val y.val
  rw [dist_eq_norm,← map_sub,norm_realization,dist_eq_norm]

theorem injective_view : Function.Injective view := by
  intro x y h
  have e := dist_view x y
  rw [h,dist_self] at e
  exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left period_pos.ne')

def state (v : SmoothField) (hv : v ∈ solenoidalFields) : X :=
  ⟨realize 0 v,(smoothStates 0).le_topologicalClosure (PhysicalPhaseSpace.realize_mem_smoothStates _ v hv)⟩

theorem view_state {v : SmoothField} (hv : v ∈ solenoidalFields) :
    view (state v hv) = physical v := realization_realize _ _

theorem velocity_view (u : X) : Velocity (view u) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show u.val ∈ closure (smoothStates 0 : Set U0) from u.property)
  have hv (n : ℕ) : Velocity (realization 0 (x n)) := by
    obtain ⟨v,hv,he⟩ := (mem_smoothStates_iff 0 _).mp (hx n)
    rw [← he,realization_realize]
    exact Planar.Periodic.physical_velocity hv
  have hl := ((realization 0).continuous.tendsto _).comp ht
  constructor
  · apply (PeriodL2.isReal_pullback_iff period_pos _).mp
    apply RealSobolevReality.isClosed_isReal.mem_of_tendsto
      (((PeriodL2.pullback period_pos).continuous.tendsto _).comp hl)
    exact Eventually.of_forall fun n =>
      (PeriodL2.isReal_pullback_iff period_pos _).mpr (hv n).1
  · apply (ForceProjection.project_iff _).mp
    exact (isClosed_eq ForceProjection.project.continuous continuous_id).mem_of_tendsto hl
      (Eventually.of_forall fun n => (ForceProjection.project_iff _).mpr (hv n).2)

theorem convergence {α : Type} {l : Filter α} {u : α → X} {x : X}
    (h : Tendsto (fun i => view (u i)) l (𝓝 (view x))) :
    Tendsto u l (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h _ (mul_pos period_pos hε)] with i hi
  rw [dist_view] at hi
  exact (mul_lt_mul_iff_right₀ period_pos).mp hi

theorem exists_view {x : L2} (hx : Velocity x) : ∃ z : X, view z = x := by
  obtain ⟨u,hu,hl⟩ := EnergyApproximation.initial_sequence hx
  let a := fun n => state (u n) (hu n)
  have ha : Tendsto (fun n => view (a n)) atTop (𝓝 x) := by
    simpa only [a,view_state] using hl
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq _ (mul_pos period_pos hε)
    refine ⟨N,fun n hn m hm => ?_⟩
    have h := hN n hn m hm
    rw [dist_view] at h
    exact (mul_lt_mul_iff_right₀ period_pos).mp h
  let := ForcedEvolution.phase_complete 0
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z,tendsto_nhds_unique ((view.continuous.tendsto z).comp hz) ha⟩

theorem approximate (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : SmoothField, ∃ hv : v ∈ solenoidalFields, dist x (state v hv) < ε := by
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp
    (show x.val ∈ closure (smoothStates 0 : Set U0) from x.property) ε hε
  obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff 0 _).mp hy
  exact ⟨v,hv,hd⟩

end SingleControl.UniformPeriodic
