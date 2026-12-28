module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.CoastError

/-!
# The rescaled perturbations are uniformly Cauchy

The fourth-order linearized energy estimate controls the L² distance
at every time. The constants are uniform because the Euler arc is fixed
and the perturbations have a common sixth-order bound.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open HigherEnergyEvolution PhysicalPulseBounds
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

theorem viscous_cauchy
    {ν h : ℝ} {Y : ℝ → SmoothField} (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (u : SmoothField) (V : ℕ → ℝ → SmoothField) (hinit : ∀ k, V k 0 = u)
    (hbound : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, t ∈ Icc (0:ℝ) h → ‖realize n (V k t)‖ ≤ M)
    (hv : ∀ k : ℕ, Viscous ν h ((k:ℝ)+1)⁻¹ Y (V k)) :
    UniformCauchySeqOn (fun k t => (realize 0 (V k t)).val) atTop (Icc (0:ℝ) h) := by
  have hy : ContinuousOn (fun t => realize (4+3) (Y t)) (Icc (0:ℝ) h) :=
    hY.cont _
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hB := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hh.le))
  obtain ⟨C,hC,hc⟩ := hbound (4+2)
  let E : ℝ → ℝ := fun r => Real.exp (linearCoefficient 4 B * h) *
    ((forcingCoefficient 4 (r*residualConstant 4 ν C))^2 * h)
  have he : Continuous E := by unfold E forcingCoefficient; fun_prop
  have he₀ : E 0 = 0 := by simp [E,forcingCoefficient]
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhds_iff.mp
    ((he.tendsto 0).eventually (gt_mem_nhds (he₀.trans_lt (sq_pos_of_pos hε))))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hd)))
  refine ⟨N,fun k hk j hj t ht => ?_⟩
  have hsum : ((k:ℝ)+1)⁻¹ + ((j:ℝ)+1)⁻¹ ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    simpa only [one_div,add_halves] using add_lt_add (hN k hk) (hN j hj)
  have hlin := linear_error hν hh hY 4 le_rfl hB hC
    (show 0 ≤ ((k:ℝ)+1)⁻¹ by positivity) (show 0 ≤ ((j:ℝ)+1)⁻¹ by positivity)
    hb (hc k) (hc j) (hv k) (hv j) ((hinit k).trans (hinit j).symm) t ht
  have hlt : ‖realize 4 (V k t - V j t)‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hlin.trans_lt (hsmall hsum))
  rw [dist_eq_norm]
  change ‖(realize 0 (V k t) - realize 0 (V j t)).val‖ < ε
  rw [← map_sub,← SobolevScale.norm_eq_underlying_of_order_zero (by norm_num)]
  exact (PhysicalFreeBounds.realize_norm_mono (by decide : 0 ≤ (4:ℕ)) _).trans_lt hlt

end ControlFoundations.ScalarForcing.Coast
