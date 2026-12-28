module
public import SingleControl.UniformPeriodicTrack

/-! # Kinetic comparison for physical solutions driven by arbitrary L² forces -/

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
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}

theorem discrepancy_tendsto {V : ℕ → SmoothField}
    (h : Tendsto (fun n => physical (V n)) atTop (𝓝 (view x)))
    (hw : w ∈ solenoidalFields) :
    Tendsto (fun n => ‖(realize 0 (V n - w)).val‖^2)
      atTop (𝓝 (dist x (state w hw)^2)) := by
  have hv := (h.dist (tendsto_const_nhds (x := physical w))).div_const period
  rw [← view_state hw,dist_view,mul_div_cancel_left₀ _ period_pos.ne'] at hv
  apply (hv.pow 2).congr'
  filter_upwards with n
  rw [dist_eq_norm,view_state,EnergyApproximation.norm_physical,
    mul_div_cancel_left₀ _ period_pos.ne',map_sub]
  rfl

theorem cost_shift_limit (hf : Input d F) {P : ℕ → ℝ → L2}
    (hp : ∀ n, MemLp (P n) 2 (volume.restrict (Icc 0 d)))
    (he : Tendsto (fun n => cost d (P n - F)) atTop (𝓝 0))
    (hg : ContinuousOn G (Icc 0 d)) :
    Tendsto (fun n => cost d (P n - G)) atTop (𝓝 (cost d (F - G))) := by
  have hm : MemLp G 2 (volume.restrict (Icc 0 d)) := hg.memLp_of_subset_isCompact (p := 2) isCompact_Icc measurableSet_Icc (Subset.refl _)
  have h0 : Tendsto (fun n => ∫ t in Icc 0 d, ‖(P n - G) t - (F - G) t‖^2) atTop (𝓝 0) := by
    simpa only [cost,Pi.sub_apply,sub_sub_sub_cancel_right] using he
  have h := (EnergyLimit.tendsto_toLp (fun n => (hp n).sub hm) (hf.lp.sub hm) h0 le_rfl).norm.pow 2
  simpa only [EnergyLimit.norm_sq] using h

theorem estimate (hν : 0 < ν) (hd : 0 < d) (hH : 0 ≤ H) (hδ : 0 < δ)
    (h : Track (ν/period^2) d H B Y Z) (hf : Input d F) {u : ℝ → L2}
    (hu : Solution ν d (view x) F u) (he : u d = view y) :
    dist y (state (Y d) (h.sol _ (right_mem_Icc.mpr hd.le))) ^ 2 ≤
      Real.exp (rate H δ * d) *
        (dist x (state (Y 0) (h.sol _ (left_mem_Icc.mpr hd.le))) ^ 2 +
          2*δ*(d*B^2 + cost d (F - fun t => physical (Z t))/period^2)) := by
  obtain ⟨w⟩ := hf.smooth hν hd hu
  have hw := w.energy.tendsto_at (right_mem_Icc.mpr hd.le)
  rw [he] at hw
  have hl := discrepancy_tendsto (V := fun n => (w.v n).state d) hw
    (h.sol _ (right_mem_Icc.mpr hd.le))
  have hr := discrepancy_tendsto (V := fun n => (w.v n).state 0) w.initial
    (h.sol _ (left_mem_Icc.mpr hd.le))
  have hc := cost_shift_limit hf (P := fun n => EnergyApproximation.drive (w.v n))
    (fun n => memLp_family _ _) w.drives h.source
  have hright := (hr.add (((hc.div_const (period^2)).const_add (d*B^2)).const_mul
    (2*δ))).const_mul (Real.exp (rate H δ * d))
  exact le_of_tendsto_of_tendsto hl hright
    (Eventually.of_forall fun n => smooth_estimate hν hd hH hδ h (w.v n))

end SingleControl.UniformPeriodic
