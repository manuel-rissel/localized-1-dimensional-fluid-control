module
public import SingleControl.UniformPeriodicInput

/-! # Uniform smoothing and stability on arbitrary balls at fixed viscosity -/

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
open PhysicalForcedReference (Reference field)
open EnergyApproximation (velocity drive memLp_data memLp_family)
open Planar.Periodic (order_one_unique order_one_data energy_existence)
variable {ν T R B M t d a b l L : ℝ} {x y : L2} {f g u v : ℝ → L2}

open ForcedEnergyEstimate (rate rate_nonneg)
open ForcedEnstrophy (l2_bounds delayed_h1_bounds)
open PhysicalSobolevLowering (realize_underlying)

theorem fixed_compact (hν : 0 < ν) (hT : 0 < T) (ha : a ∈ Ioc 0 T) (M R : ℝ) :
    ∃ L : Set X, IsCompact L ∧
      ∀ {x f u}, Input T f → ‖x‖ ≤ M → cost T f ≤ R → Solution ν T x f u →
      ∀ t ∈ Icc a T, ∃ z ∈ L, view z = u t := by
  obtain ⟨B,hB,h⟩ := delayed_h1_bounds (div_pos hν (sq_pos_of_pos period_pos))
    hT ha (((M+1)/period)^2) ((R+1)/period^2)
  obtain ⟨L,hL,hl⟩ := compact_ball (Real.sqrt B)
  refine ⟨L,hL,?_⟩
  intro x f u hf hx hc hu t ht
  obtain ⟨w⟩ := hf.smooth hν hT hu
  have ht' : t ∈ Icc 0 T := Icc_subset_Icc_left ha.1.le ht
  apply (show (∃ z ∈ L, view z = u t) ↔ u t ∈ view '' L from Iff.rfl).mpr
  apply (hL.image view.continuous).isClosed.mem_of_tendsto (w.energy.tendsto_at ht')
  filter_upwards [normalized_bounds hf w hx hc] with n hn
  let v := (w.v n).state t
  have hv : v ∈ solenoidalFields := (w.v n).divergence t ht'
  have h1 := (h (w.v n) hn.1 hn.2).1 t ht
  refine ⟨state v hv,hl _ (realize 1 v) ?_ ?_,view_state hv⟩
  · exact (realize_underlying 0 v).trans (realize_underlying 1 v).symm
  exact (Real.le_sqrt (norm_nonneg _) hB).mpr h1

theorem relative_limit (hν : 0 < ν) (hT : 0 < T)
    (hf : Input T f) (hu : Solution ν T x f u) (w : DelayedBounds.Data 1 ν T y f v)
    (hB : ∀ᶠ n in atTop, (∫ s in Icc 0 T, ‖realize 1 ((w.v n).state s)‖^2) ≤ B)
    (ht : t ∈ Icc 0 T) :
    dist (u t) (v t) ^ 2 ≤
      Real.exp ((2 + 2 * (ν / period^2)) * T + rate (ν / period^2) * B) *
        dist x y ^ 2 := by
  let C := Real.exp ((2 + 2 * (ν / period^2)) * T + rate (ν / period^2) * B)
  have hleft := (tendsto_const_nhds (x := u t) |>.dist (w.energy.tendsto_at ht)).pow 2
  have hright := ((((tendsto_const_nhds (x := x)).dist w.initial).pow 2).add
    w.drives).const_mul C
  rw [add_zero] at hright
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hB] with n hn
  simp only [dist_eq_norm]
  have h := EnergyComparison.relative_estimate hν hT hu hf.lp (w.v n) ht
  simp_rw [norm_sub_rev (f _) (drive _ _)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn
    (rate_nonneg (div_pos hν (sq_pos_of_pos period_pos)))))

theorem fixed_uniform (hν : 0 < ν) (hT : 0 < T) (M R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x y f u v}, Input T f → ‖x‖ ≤ M → cost T f ≤ R →
      Solution ν T x f u → Solution ν T y f v →
      ∀ t ∈ Icc 0 T, dist (u t) (v t) ≤ C * dist x y := by
  obtain ⟨B,_,h⟩ := l2_bounds (T := T) (div_pos hν (sq_pos_of_pos period_pos))
    (((M+1)/period)^2) ((R+1)/period^2)
  let C := Real.exp ((2 + 2 * (ν / period^2)) * T + rate (ν / period^2) * B)
  have hC : 0 < C := Real.exp_pos _
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro x y f u v hf hx hc hu hv t ht
  obtain ⟨w⟩ := hf.smooth hν hT hu
  have hb : ∀ᶠ n in atTop, (∫ s in Icc 0 T, ‖realize 1 ((w.v n).state s)‖^2) ≤ B := by
    filter_upwards [normalized_bounds hf w hx hc] with n hn
    exact (h (w.v n) 0 ⟨le_rfl,hT.le⟩ hn.1 hn.2).2
  rw [dist_comm (u t),dist_comm x,← sq_le_sq₀ dist_nonneg (by positivity),
    mul_pow,Real.sq_sqrt hC.le]
  exact relative_limit hν hT hf hv w hb ht

end SingleControl.UniformPeriodic
