module
public import SingleControl.UniformPeriodicClock

/-! # Free comparison on one cell of a mesh for an auxiliary force

Subtract a frozen, linearly growing velocity. The endpoint correction
uses one available direction, and the mesh is chosen at fixed scale.
-/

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

open PhysicalDriftLipschitz (forced_rhs_eq lipschitzConstant)
open PhysicalFreeBounds (realize_norm_mono)

def corrected (Y : ℝ → SmoothField) (w : SmoothField) (s t : ℝ) :=
  Y (s+t) - t • w

theorem freeze_control (hd : 0 ≤ d)
    (hz : ContinuousOn (fun t => realize 3 (Z t)) (Icc 0 d))
    (hL : 0 ≤ L) (hH : 0 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 η, s+t ≤ d →
      ‖realize 3 (t • Z s)‖ ≤ 1 ∧
      lipschitzConstant 0 L (H+1) * ‖realize 3 (t • Z s)‖ +
        ‖realize 0 (Z (s+t)) - realize 0 (Z s)‖ ≤ 1 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  let A := lipschitzConstant 0 L (H+1)
  have hA : 0 ≤ A := PhysicalDriftLipschitz.lipschitzConstant_nonneg 0 hL (by positivity)
  have hn := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr hd))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hz) (1/2) (by norm_num)
  refine ⟨min (δ/2) ((1/2)/((A+1)*(M+1))),lt_min (by positivity) (by positivity),?_⟩
  intro s hs t ht hs'
  have hi : ‖realize 0 (Z (s+t)) - realize 0 (Z s)‖ ≤ 1/2 := by
    rw [← map_sub]
    apply (realize_norm_mono (show 0 ≤ 3 by decide) _).trans
    rw [map_sub,← dist_eq_norm]
    apply le_of_lt
    apply h (s+t) (show s+t ∈ Icc 0 d from ⟨add_nonneg hs.1 ht.1,hs'⟩) s hs
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg ht.1]
    linarith only [ht.2.trans (min_le_left _ _),hδ]
  have hb := (le_div_iff₀ (by positivity : 0 < (A+1)*(M+1))).mp
    (ht.2.trans (min_le_right _ _))
  have he : (A+1)*‖realize 3 (t • Z s)‖ ≤ 1/2 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hM s hs).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) ht.1).trans hb
  have hk := mul_nonneg hA (norm_nonneg (realize 3 (t • Z s)))
  change _ ∧ A * _ + _ ≤ 1
  constructor <;> linarith only [he,hi,hk,norm_nonneg (realize 3 (t • Z s))]

theorem corrected_rhs {z : U0} (hq : q ∈ solenoidalFields) (hν : ν ∈ Icc 0 L)
    (hb : ‖rhs 0 ν p q - z‖ ≤ B) (hp : ‖realize 3 p‖ ≤ H)
    (hh : ‖realize 3 (t • w)‖ ≤ 1)
    (hc : lipschitzConstant 0 L (H+1) * ‖realize 3 (t • w)‖ +
      ‖realize 0 q - realize 0 w‖ ≤ 1) :
    ‖rhs 0 ν (p - t • w) 0 - (z - realize 0 w)‖ ≤ B+1 := by
  have ht : ‖realize 3 (p - t • w)‖ ≤ H+1 := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hp hh)
  have hd := drift_lipschitz hν ht (hp.trans (le_add_of_nonneg_right zero_le_one))
  rw [sub_right_comm p,sub_self,zero_sub,map_neg,norm_neg] at hd
  have he : rhs 0 ν (p - t • w) 0 - (z - realize 0 w) =
      (rhs 0 ν p q - z) + ((SmoothFreeEvolution.rhs 0 ν (p - t • w) -
      SmoothFreeEvolution.rhs 0 ν p) - (realize 0 q - realize 0 w)) := by
    rw [forced_rhs_eq,map_zero,map_zero,forced_rhs_eq,
      PhysicalPhaseSpace.projection_realize 0 q hq]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hb ((norm_sub_le _ _).trans
    ((add_le_add hd le_rfl).trans hc)))

theorem corrected_track {s : ℝ} (hy : Track ν d H B Y Z)
    (hz : ∀ r ∈ Icc 0 d, Z r ∈ solenoidalFields)
    (hν : ν ∈ Icc 0 L) (hs : s ∈ Icc 0 d) (he : s+b ≤ d)
    (hc : ∀ t ∈ Icc 0 b, ‖realize 3 (t • Z s)‖ ≤ 1 ∧
      lipschitzConstant 0 L (H+1) * ‖realize 3 (t • Z s)‖ +
        ‖realize 0 (Z (s+t)) - realize 0 (Z s)‖ ≤ 1) :
    Track ν b (H+1) (B+1) (corrected Y (Z s) s) (fun _ => 0) := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 b) : s+t ∈ Icc 0 d :=
    ⟨add_nonneg hs.1 ht.1,(add_le_add le_rfl ht.2).trans he⟩
  refine ⟨fun t ht => solenoidalFields.sub_mem (hy.sol _ (hm t ht))
    (solenoidalFields.smul_mem _ (hz s hs)),?_,?_,continuousOn_const⟩
  · intro t ht
    rw [corrected,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hy.high _ (hm t ht)) (hc t ht).1)
  intro t ht
  obtain ⟨z,hz',hb⟩ := hy.residual _ (hm t ht)
  refine ⟨z - realize 0 (Z s),?_,corrected_rhs (hz _ (hm t ht)) hν hb
    (hy.high _ (hm t ht)) (hc t ht).1 (hc t ht).2⟩
  have hw := hz'.scomp t ((hasDerivAt_id' t).const_add s)
  simp only [Function.comp_def,one_smul] at hw
  simp only [corrected,map_sub,map_smul]
  simpa only [one_smul] using hw.fun_sub ((hasDerivAt_id' t).smul_const (realize 0 (Z s)))

end SingleControl.UniformPeriodic
