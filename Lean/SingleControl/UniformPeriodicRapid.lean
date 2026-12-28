module
public import SingleControl.UniformPeriodicMesh
public import ScalarForcing.Coast

/-! # Exact viscous cancellation for the rapid Euler comparison -/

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
open Energy.Torus (Driven)
open ControlFoundations.ScalarForcing.Coast (Affine Homogeneous ansatz time_mem)
open PhysicalPulseBounds (residualConstant)
variable {A : CanonicalLinearizedProjection.Family} {V : ℝ → SmoothField}
  {S N C : ℝ}

open PhysicalQuadratic (selfConvection)
open CoreTransportSobolev (projectedMixed)
open ViscousProfiles (viscousSobolev)
open PhysicalScaling

def action (A : CanonicalLinearizedProjection.Family) (δ t : ℝ) : SmoothField :=
  (δ⁻¹)^2 • field A (t/δ)

theorem driven_drift (ν c : ℝ) (u v f : SmoothField) (hf : f ∈ solenoidalFields) :
    rhs 0 ν (c • u + v) (c^2 • f) - SmoothFreeEvolution.rhs 0 ν v =
      c ^ 2 • (realize 0 f - selfConvection 0 u (smooth _) (periodic _)) +
        c • ((-ν) • viscousSobolev 0 u (smooth _) (periodic _) -
          projectedMixed 0 u v (smooth _) (smooth _) (periodic _) (periodic _)) := by
  have hv : viscousSobolev 0 (c • u + v : SmoothField) (smooth _) (periodic _) =
      c • viscousSobolev 0 u (smooth _) (periodic _) +
        viscousSobolev 0 v (smooth _) (periodic _) :=
    viscousSobolev_scaledField 0 u v (smooth _) (smooth _) (periodic _) (periodic _) c
  have hb : selfConvection 0 (c • u + v : SmoothField) (smooth _) (periodic _) =
      c^2 • selfConvection 0 u (smooth _) (periodic _) +
        c • projectedMixed 0 u v (smooth _) (smooth _) (periodic _) (periodic _) +
          selfConvection 0 v (smooth _) (periodic _) :=
    selfConvection_scaledField 0 u v (smooth _) (smooth _) (periodic _) (periodic _) c
  rw [PhysicalDriftLipschitz.forced_rhs_eq,PhysicalPhaseSpace.projection_realize _
    _ (solenoidalFields.smul_mem _ hf),map_smul]
  unfold SmoothFreeEvolution.rhs
  rw [hv,hb]
  module

theorem driven_derivative (hy : Driven A S Y) (hv : Affine ν S Y V)
    (hδ : 0 < δ) (ht : t ∈ Icc 0 (δ*S)) :
    HasDerivAt (fun r => realize 0 (ansatz Y V δ r))
      (rhs 0 ν (ansatz Y V δ t) (action A δ t) - SmoothFreeEvolution.rhs 0 ν (V (t/δ))) t := by
  have hs := time_mem hδ ht
  have he := hasDerivAt_rescaledCurve hδ.ne' (hy.deriv 0 _ hs) (hv.deriv 0 _ hs)
  rw [mul_div_cancel₀ _ hδ.ne'] at he
  simp only [ansatz,map_add,map_smul,action,driven_drift _ _ _ _ _ (hy.force _ hs)]
  exact he

theorem action_continuous (hy : Driven A S Y) (hδ : 0 < δ) (m : ℕ) :
    ContinuousOn (fun t => realize m (action A δ t)) (Icc 0 (δ*S)) := by
  simp only [action,map_smul]
  exact continuousOn_const.smul ((hy.cont m).comp (continuous_id.div_const _).continuousOn
    (fun _ ht => time_mem hδ ht))

theorem driven_track (hy : Driven A S Y) (hv : Affine ν S Y V)
    (hν : ν ∈ Icc 0 L) (hδ : 0 < δ)
    (hn : ∀ s ∈ Icc 0 S, ‖realize 3 (Y s)‖ ≤ N)
    (hc : ∀ s ∈ Icc 0 S, ‖realize 3 (V s)‖ ≤ C) :
    Track ν (δ*S) ((N+δ*C)/δ) (residualConstant 0 L C) (ansatz Y V δ) (action A δ) := by
  refine ⟨fun t ht => solenoidalFields.add_mem
    (solenoidalFields.smul_mem _ (hy.sol _ (time_mem hδ ht)))
    (hv.sol _ (time_mem hδ ht)),?_,?_,?_⟩
  · intro t ht
    exact (le_div_iff₀' hδ).mpr (ScalarForcing.Coast.ansatz_bound 3 hδ hn hc ht)
  · intro t ht
    refine ⟨_,driven_derivative hy hv hδ ht,?_⟩
    rw [sub_sub_cancel]
    exact drift_bound hν (hc _ (time_mem hδ ht))
  simp only [← realization_realize 0]
  exact (realization 0).continuous.comp_continuousOn (action_continuous hy hδ 0)

end SingleControl.UniformPeriodic
