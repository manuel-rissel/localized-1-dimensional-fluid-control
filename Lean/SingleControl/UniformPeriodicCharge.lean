module
public import SingleControl.UniformPeriodicClock
public import SingleControl.UniformReturnMoves

/-! # The additive load budget on adjacent physical time cells -/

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
variable {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {s r : ℝ}
  {K : Set X} {ε η : ℝ}

def charge (δ B s t : ℝ) (q : Parameters l L R T) :=
  2*δ*((t-s)*B^2 + (∫ u in s..t, ‖q.F u‖^2)/period^2)

theorem charge_zero (δ B s : ℝ) :
    (charge δ B s s : Parameters l L R T → ℝ) = 0 := by
  funext q
  simp [charge]

theorem charge_add (δ B : ℝ) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t) (he : t ≤ T) :
    (charge δ B s t : Parameters l L R T → ℝ) = charge δ B s r + charge δ B r t := by
  funext q
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable (fun t => ‖q.F t‖^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (q.input.integrable.mono_set (Icc_subset_Icc ha hb))
  rw [Pi.add_apply]
  unfold charge
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ hs hr (ht.trans he))
    (hi _ _ (hs.trans hr) ht he)]
  ring

theorem charge_nonneg (hδ : 0 < δ) (B : ℝ) (hst : s ≤ t) (q : Parameters l L R T) :
    0 ≤ charge δ B s t q := by
  have hi : 0 ≤ ∫ u in s..t, ‖q.F u‖^2 :=
    intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
  have h := sub_nonneg.mpr hst
  unfold charge
  positivity

theorem charge_cost (δ B : ℝ) (hs : s ≤ t) (q : Parameters l L R T) :
    charge δ B s t q =
      2*δ*((t-s)*B^2 + cost (t-s) (fun u => q.F (s+u))/period^2) := by
  rw [charge,cost,ForceCost.shift_integral (fun u => ‖q.F u‖^2) s (sub_nonneg.mpr hs),
    add_sub_cancel,intervalIntegral.integral_of_le hs,integral_Icc_eq_integral_Ioc]

theorem charge_bound (hδ : 0 < δ) (B : ℝ) (hw : Window T s t) (q : Parameters l L R T) :
    charge δ B s t q ≤ 2*δ*((t-s)*B^2 + (R/period)^2/period^2) := by
  rw [charge_cost _ _ hw.2.1.le]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((q.input.shift_cost hw).trans q.bound) (sq_nonneg _))) (by positivity)

end SingleControl.UniformPeriodic
