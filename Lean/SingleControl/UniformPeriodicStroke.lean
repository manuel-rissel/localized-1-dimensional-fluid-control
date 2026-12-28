module
public import SingleControl.UniformPeriodicPulse

/-! # A common smooth command for a shift of every incoming velocity -/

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
variable {ι : Type} [Fintype ι] {W : ι → X} {u v : ℝ → ι → ℝ → ℝ}
  {f g : Family l L R T}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}

open PhysicalPulseBounds (residualConstant)
variable {g' : ℝ → ℝ} {α : ℝ} {D : ι → ℝ}

theorem stroke_force (hD : physical w = ∑ i, D i • view (W i)) :
    (fun t => drive F W (stroke D g' α) (a+t)) - (fun t => physical (slope w g' a α t)) =
      (fun t => F (a+t)) := by
  funext t
  have he : physical (slope w g' a α t) = (α * deriv g' (a+t)) • physical w := by
    rw [slope,← realization_realize 0,map_smul,map_smul,realization_realize]
  rw [Pi.sub_apply,drive,he,hD,Finset.smul_sum]
  apply sub_eq_iff_eq_add.mpr
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,mul_right_comm]
  rfl

theorem pulse_initial (hg : Ramp a b g') (hp : p ∈ solenoidalFields)
    (h : pulse p w g' a α 0 ∈ solenoidalFields) :
    state (pulse p w g' a α 0) h = state p hp := by
  apply Subtype.ext
  change realize 0 (pulse p w g' a α 0) = realize 0 p
  rw [pulse,add_zero,hg.start,mul_zero,zero_smul,add_zero]

theorem pulse_terminal (hg : Ramp a b g') (hp : p ∈ solenoidalFields) (hw : w ∈ solenoidalFields)
    (h : pulse p w g' a α (b-a) ∈ solenoidalFields) :
    state (pulse p w g' a α (b-a)) h = state p hp + α • state w hw := by
  apply Subtype.ext
  change realize 0 (pulse p w g' a α (b-a)) = realize 0 p + α • realize 0 w
  rw [pulse,add_sub_cancel,hg.stop,mul_one,map_add,map_smul]

theorem stroke_error (hl : 0 < l) (hab : Window T a b) (hg : Ramp a b g')
    (hD : physical w = ∑ i, D i • view (W i)) (hα : |α| ≤ M)
    (hp : p ∈ solenoidalFields) (hw : w ∈ solenoidalFields)
    (hH : 0 ≤ H) (h : ‖realize 3 p‖ + M * ‖realize 3 w‖ ≤ H)
    (q : Parameters l L R T) (hy : End q.ν a b (drive q.F W (stroke D g' α)) x y) :
    dist y (state p hp + α • state w hw)^2 ≤
      Real.exp (rate H (b-a) * (b-a)) *
      (dist x (state p hp)^2 + 2*(b-a)*((b-a)*residualConstant 0 (L/period^2) H^2 +
        (R/period)^2/period^2)) := by
  have hd := sub_pos.mpr hab.2.1
  have hν := hl.trans_le q.band.1
  have hν' : q.ν/period^2 ∈ Icc 0 (L/period^2) :=
    ⟨div_nonneg hν.le (sq_nonneg _),div_le_div_of_nonneg_right q.band.2 (sq_nonneg _)⟩
  obtain ⟨U,hU,eU⟩ := hy
  have he := estimate hν hd hH hd (pulse_track hg hα hp hw hν' h)
    ((drive_mem q W (hg.commands D) α).shift hab) hU eU
  rw [pulse_initial hg hp,pulse_terminal hg hp hw,stroke_force hD] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right ((q.input.shift_cost hab).trans q.bound) (sq_nonneg _)))
      (mul_nonneg zero_le_two hd.le))) (Real.exp_pos _).le)

end SingleControl.UniformPeriodic
