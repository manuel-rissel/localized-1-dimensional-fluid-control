module
public import SingleControl.UniformPeriodicKinetic

/-! # Smooth energy tracking on a full interval -/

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

theorem differential_bound (hT : 0 < T) (hH : 0 ≤ H) (hδ : 0 < δ) {E : ℝ → ℝ}
    (he : 0 ≤ E 0) (hc : ContinuousOn E (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ r, HasDerivAt E r t ∧
      r ≤ rate H δ * E t + 2*δ*(B^2 + ‖F t‖^2/period^2)) :
    E T ≤ Real.exp (rate H δ * T) *
      (E 0 + 2*δ*(T*B^2 + cost T F/period^2)) := by
  have h (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ rate H δ * E t + 2*δ*(B^2 + ‖F t‖^2/period^2) := by
    obtain ⟨r,hr,hr'⟩ := hd t ht
    rw [hr.deriv]
    exact ⟨hr,hr'⟩
  have hi : ContinuousOn (fun t => 2*δ*(B^2 + ‖F t‖^2/period^2)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add ((hf.norm.pow 2).div_const _))
  have hw := ForcedEnergyEstimate.dissipative_gronwall (A := fun _ => rate H δ)
    (E' := deriv E) (H := fun _ => 0) ∅ hc he (fun t ht _ => (h t ht).1)
    continuous_const.integrableOn_Icc continuous_const.integrableOn_Icc
    (hi.integrableOn_compact isCompact_Icc) (fun _ => rate_nonneg hH hδ)
    (fun _ => le_rfl) (fun _ => by positivity) (fun _ _ _ => continuousAt_const)
    (fun _ _ _ => continuousAt_const)
    (fun t ht _ => hi.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht _ => by rw [add_zero]; exact (h t ht).2) (right_mem_Icc.mpr hT.le)
  have hj : IntervalIntegrable (fun s => ‖F s‖^2) volume 0 T :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hT.le
  rw [intervalIntegral.integral_zero,add_zero,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_comm T,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hj.div_const _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc] at hw
  exact hw

theorem Track.low (h : Track ν d H B Y Z) :
    ContinuousOn (fun t => realize 0 (Y t)) (Icc 0 d) := by
  intro t ht
  obtain ⟨_,h',_⟩ := h.residual t ht
  exact h'.continuousAt.continuousWithinAt

def discrepancy (V Y : ℝ → SmoothField) (t : ℝ) :=
  ‖(realize 0 (V t - Y t)).val‖^2

theorem discrepancy_continuous {V : ℝ → SmoothField}
    (hV : ContinuousOn (fun t => realize 0 (V t)) (Icc 0 d))
    (hY : ContinuousOn (fun t => realize 0 (Y t)) (Icc 0 d)) :
    ContinuousOn (discrepancy V Y) (Icc 0 d) := by
  unfold discrepancy
  simp only [map_sub,← zero_norm]
  exact (hV.sub hY).norm.pow _

theorem discrepancy_derivative {V : ℝ → SmoothField} {r s : U0}
    (hV : HasDerivAt (fun t => realize 0 (V t)) r t)
    (hY : HasDerivAt (fun t => realize 0 (Y t)) s t) :
    HasDerivAt (discrepancy V Y)
      (2 * (inner ℂ (r-s).val (realize 0 (V t-Y t)).val).re) t := by
  unfold discrepancy
  simp only [map_sub]
  exact norm_sq_hasDerivAt (w := fun r => (realize 0 (V r)-realize 0 (Y r)).val)
    (wdot := (r-s).val) (((TorusSobolev.inclusion ((0 : ℕ) : ℝ)
    (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hV.sub hY))

theorem smooth_estimate (hν : 0 < ν) (hd : 0 < d) (hH : 0 ≤ H) (hδ : 0 < δ)
    (h : Track (ν/period^2) d H B Y Z) (u : Reference (ν / period^2) d) :
    discrepancy u.state Y d ≤ Real.exp (rate H δ * d) *
      (discrepancy u.state Y 0 + 2*δ*(d*B^2 +
        cost d (fun t => EnergyApproximation.drive u t - physical (Z t))/period^2)) := by
  have hf : Continuous (fun t => EnergyApproximation.drive u t) := by
    simp only [EnergyApproximation.drive,← realization_realize 0]
    exact (realization 0).continuous.comp (PhysicalForcedReference.field_contDiff u.force 0).continuous
  apply differential_bound (E := discrepancy u.state Y) (B := B)
    (F := fun t => EnergyApproximation.drive u t - physical (Z t)) hd hH hδ (sq_nonneg _) (discrepancy_continuous (u.state_continuousOn 0)
    h.low) (hf.continuousOn.sub h.source)
  intro t ht
  have ht' := mem_Icc_of_Ioo ht
  obtain ⟨z,hz,hb⟩ := h.residual t ht'
  exact ⟨_,discrepancy_derivative (u.hasDerivAt 0 t ht') hz,kinetic
    (div_nonneg hν.le (sq_nonneg _)) hδ _ _ (u.divergence t ht') (h.sol _ ht')
    (h.high _ ht') _ _ hb⟩

end SingleControl.UniformPeriodic
