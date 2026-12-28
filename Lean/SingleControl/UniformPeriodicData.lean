module
public import SingleControl.UniformPeriodicUniform
public import SingleControl.UniformReturnCommands

/-! # Periodic energy endpoints on arbitrary subintervals -/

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
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}

structure Parameters (l L R T : ℝ) where
  ν : ℝ
  band : ν ∈ Icc l L
  F : ℝ → L2
  input : Input T F
  mass : period^2 * cost T F ≤ R^2

abbrev Family (l L R T : ℝ) := Sheet X (Parameters l L R T)

theorem Parameters.bound (q : Parameters l L R T) : cost T q.F ≤ (R/period)^2 := by
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos period_pos),mul_comm]
  exact q.mass

def End (ν a b : ℝ) (F : ℝ → L2) (x y : X) : Prop :=
  ∃ u, Solution ν (b-a) (view x) (fun t => F (a+t)) u ∧ u (b-a) = view y

theorem Input.shift (hf : Input T F) (hab : Window T a b) :
    Input (b-a) (fun t => F (a+t)) := by
  have hb : a+(b-a) ≤ T := by rw [add_sub_cancel]; exact hab.2.2
  refine ⟨ForceCost.shift_mem hf.mem hab.1 hb,?_⟩
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) (Icc_subset_Icc hab.1 hb)
  exact (ForceCost.translate _ _).quasiMeasurePreserving.ae (hf.real.filter_mono (ae_mono hμ))

theorem Input.shift_cost (hf : Input T F) (hab : Window T a b) :
    cost (b-a) (fun t => F (a+t)) ≤ cost T F :=
  ForceCost.shift_le hf.integrable (fun _ => sq_nonneg _) hab.1 (sub_nonneg.mpr hab.2.1.le)
    (by rw [add_sub_cancel]; exact hab.2.2)

theorem exists_end (hν : 0 < ν) (hab : Window T a b) (hf : Input T F) (x : X) :
    ∃ y, End ν a b F x y := by
  have hd := sub_pos.mpr hab.2.1
  obtain ⟨u,hu⟩ := (hf.shift hab).solve hν hd (velocity_view x)
  obtain ⟨y,hy⟩ := exists_view (hu.solenoidal _ (right_mem_Icc.mpr hd.le))
  exact ⟨y,u,hu,hy.symm⟩

theorem End.unique (hy : End ν a b F x y) (hz : End ν a b F x z)
    (hν : 0 < ν) (hab : Window T a b) (hf : Input T F) : y = z := by
  obtain ⟨u,hu,ey⟩ := hy
  obtain ⟨v,hv,ez⟩ := hz
  apply injective_view
  rw [← ey,← ez]
  have hd := sub_pos.mpr hab.2.1
  exact (hf.shift hab).unique hν hd hu hv (right_mem_Icc.mpr hd.le)

theorem End.congr (hy : End ν a b F x y) (he : EqOn F G (Icc a b)) : End ν a b G x y := by
  obtain ⟨u,hu,ey⟩ := hy
  refine ⟨u,ForceProjection.solution_congr ?_ hu,ey⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact congrArg ForceProjection.project (he ⟨le_add_of_nonneg_right ht.1,by linarith [ht.2]⟩)

open WeakGluing (join join_left join_right join_solution join_terminal)

theorem End.merge (hy : End ν a b F x y) (hz : End ν b c F y z)
    (hab : a < b) (hbc : b < c) : End ν a c F x z := by
  obtain ⟨u,hu,ey⟩ := hy
  obtain ⟨v,hv,ez⟩ := hz
  rw [← ey] at hv
  have h := join_solution (sub_pos.mpr hab) (sub_pos.mpr hbc) hu hv
  have he : c-a = b-a+(c-b) := by ring
  unfold End
  rw [he]
  refine ⟨_,ForceProjection.solution_congr ?_ h,(join_terminal _ _ (sub_pos.mpr hbc) _ _).trans ez⟩
  filter_upwards with t
  apply congrArg ForceProjection.project
  by_cases ht : t ≤ b-a
  · exact join_left _ _ ht
  rw [join_right _ _ (lt_of_not_ge ht)]
  exact congrArg F (show b+(t-(b-a)) = a+t by ring)

end SingleControl.UniformPeriodic
