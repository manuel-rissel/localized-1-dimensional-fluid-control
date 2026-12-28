module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughPhysicalTrajectories
public import FlowAnalysis.PhysicalPressureRecovery
public import FlowAnalysis.RealSolenoidalRetraction

@[expose] public section

/-!
# Physical phase and pressure for the rough-initial controlled witness

Continuity of the actual L2 state carries reality and weak solenoidality
to its rough initial trace. The pressure recovery identity gives the
velocity-pressure equation off the finite switching set and hence almost
everywhere in the physical time interval. These results do not introduce
an existence assumption or identify a particular external solution class.
-/

noncomputable section

namespace FlowAnalysis.RoughPhysicalPressure

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusReal TorusWeakDivergence
open RealOrderPhysicalTrajectories RealSolenoidalRetraction PhysicalPressureRecovery
open scoped Topology

variable {r ν T : ℝ} {E : Submodule ℝ SmoothField}
  {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)

include w

theorem positive_state_retraction {t : ℝ} (ht : 0 < t) :
    retraction ((0 : ℕ) : ℝ) (w.state t) = w.state t := by
  rw [← w.state_matches t ht]
  exact retraction_realize 0 (w.smoothState t) (w.state_divergence t ht)

theorem initial_retraction : retraction ((0 : ℕ) : ℝ) x = x := by
  have hc : IsClosed {u : Sobolev ((0 : ℕ) : ℝ) | retraction ((0 : ℕ) : ℝ) u = u} :=
    isClosed_eq (retraction ((0 : ℕ) : ℝ)).continuous continuous_id
  have hlim : Tendsto w.state (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto w.state (𝓝[>] (0 : ℝ)) (𝓝 (w.state 0)) :=
      w.state_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [w.initial] using h
  apply hc.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positive_state_retraction w ht

theorem initial_isReal : IsReal x.val := by
  rw [← initial_retraction w]
  exact retraction_isReal ((0 : ℕ) : ℝ) x

theorem initial_isWeaklySolenoidal : IsWeaklySolenoidal x.val := by
  rw [← initial_retraction w]
  exact retraction_isWeaklySolenoidal ((0 : ℕ) : ℝ) x

theorem velocity_pressure_equation (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => realizeReal r (w.smoothState q))
      (velocityPressureRhs r ν (w.smoothState t) (w.force t)) t := by
  rw [← rhsReal_eq_velocityPressureRhs]
  exact w.equation t ht hs

theorem hasDerivAt_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    HasDerivAt (fun q => realizeReal r (w.smoothState q))
      (rhsReal r ν (w.smoothState t) (w.force t)) t := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ (w.switches : Set ℝ) :=
    w.switches.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hnot
  exact w.equation t ht hnot

theorem velocity_pressure_equation_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    deriv (fun q => realizeReal r (w.smoothState q)) t +
      ν • realizeReal r (PhysicalTranslatedControl.laplacianField (w.smoothState t)) +
      realizeReal r (PhysicalTranslatedControl.transportField (w.smoothState t) (w.smoothState t)) +
      realizeReal r (pressureGradient (w.smoothState t) (w.force t)) =
      realizeReal r (w.force t) := by
  filter_upwards [hasDerivAt_ae w] with t ht
  rw [ht.deriv, rhsReal_eq_velocityPressureRhs]
  unfold velocityPressureRhs
  abel

/-- The equation also differentiates the actual L2 state, not only its
smooth positive-time representative. -/
theorem actual_state_velocity_pressure (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt w.state
      (velocityPressureRhs ((0 : ℕ) : ℝ) ν (w.smoothState t) (w.force t)) t := by
  rw [← rhsReal_eq_velocityPressureRhs, rhsReal_nat]
  exact RoughPhysicalTrajectories.state_hasDerivAt w ht hs

theorem actual_state_velocity_pressure_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    deriv w.state t +
      ν • realize 0 (PhysicalTranslatedControl.laplacianField (w.smoothState t)) +
      realize 0 (PhysicalTranslatedControl.transportField (w.smoothState t) (w.smoothState t)) +
      realize 0 (pressureGradient (w.smoothState t) (w.force t)) =
      realize 0 (w.force t) := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ (w.switches : Set ℝ) :=
    w.switches.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hnot
  rw [(actual_state_velocity_pressure w t ht hnot).deriv]
  simp only [velocityPressureRhs, realizeReal_nat]
  abel

end FlowAnalysis.RoughPhysicalPressure
