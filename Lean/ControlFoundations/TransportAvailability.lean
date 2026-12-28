module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TwoPulse
public import ControlFoundations.InjectedReturn

/-!
# Transporting an available increment by a stationary Euler field

The nonlinear solutions here have the initial velocity v, without a
large initial displacement. During the first part of the return the
background is driven by Y. The injection is made in the direction W(0).
Only Y and W(0) occur in the force. Both may already be limits of controls
in the original space E. For each fixed duration the replacement theorem
then supplies an actual control in E.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TransportAvailability

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open CoreTransportSobolev PhysicalQuadratic PhysicalPhaseSpace
open PhysicalForcedReference PhysicalControlReachability
open ControlFoundations.TwoPulse ControlFoundations.InjectedReturn
open scoped Topology

abbrev Plane := ℝ × ℝ

def reference {ν : ℝ} (hν : 0 < ν) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (amp δ : ℝ) : Reference ν δ :=
  (ConstructedSmoothEvolution.smoothForce ν hν).reference v hv
    (family Y Z amp δ) δ

@[simp] theorem reference_initial {ν : ℝ} (hν : 0 < ν) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (amp δ : ℝ) :
    (reference hν Y Z v hv amp δ).state 0 = v :=
  (ConstructedSmoothEvolution.smoothForce ν hν).initial v _

/-- For every smooth incoming state, the final nonlinear velocity tends
to that state plus an arbitrary real multiple of the transported field. -/
theorem endpoint_tendsto {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 2 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (amp : ℝ) :
    Tendsto (fun δ => realize m ((reference hν Y (W 0) v hv amp δ).state δ))
      (𝓝[>] 0) (𝓝 (realize m v + amp • realize m (W 1))) := by
  let K := correction ν Y
  have hK : K ∈ solenoidalFields := correction_solenoidal ν Y hY
  have hstart := state_initial Y v K hY W amp hv
  have hend := state_terminal Y v K hY W amp hv
  have hZ := hWd 0 (by norm_num)
  rw [← map_smul, ← map_add, ← hend]
  apply PhysicalHydrodynamicConvergence.endpoint_tendsto m hm hν.le
    (background Y) (state Y v K hY W amp)
    (fun n => backgroundDerivative n Y) (fun n => stateDerivative n Y v K hY W amp)
    (fun n => source n K W amp) (reference hν Y (W 0) v hv amp)
  · exact fun t _ => background_divergence Y hY t
  · exact fun t _ => state_divergence Y v K hY W amp hK hWd t
  · exact fun n t _ => background_hasDerivAt n Y t
  · exact fun n t _ => state_hasDerivAt n Y v K hY W amp hv
      (correction_kernel ν Y n (hkernel n)) (hW n) t
  · exact background_zero Y
  · exact background_one Y
  · intro δ _
    rw [reference_initial,hstart]
  · intro n δ hδ t _
    exact scaled_force Y (W 0) amp ν hδ t n hY hZ (hstat n)
  · exact fun n t _ => state_equation n Y v K hY W amp t
  · exact fun n => (source_continuous n K W amp).continuousOn
  · obtain ⟨B,hB,hbound⟩ := exists_background_derivative_bound Y
    exact ⟨B,hB,fun t ht => hbound t ⟨ht.1,ht.2.le⟩⟩

/-- Replacement is applied at a fixed positive time δ, chosen after
taking the nonlinear limit. No estimate uniform in the size of the
singular force is required of the replacement procedure. -/
theorem available {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (E : Submodule ℝ SmoothField) (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hAY : (reachability (ConstructedSmoothEvolution.freeData ν hν) m E).Available (realize m Y))
    (hAZ : (reachability (ConstructedSmoothEvolution.freeData ν hν) m E).Available
      (realize m (W 0)))
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s) :
    (reachability (ConstructedSmoothEvolution.freeData ν hν) m E).Available
      (realize m (W 1)) := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let Ψ := CanonicalFreeEndpoint.endpoint hν D m
  obtain ⟨hΦ,hc,hj⟩ := PhysicalEndpointExtension.extension_conditions D m Ψ
    (CanonicalFreeEndpoint.endpoint_compatible hν D m)
    (CanonicalFreeEndpoint.endpoint_continuous hν D m)
    (CanonicalFreeEndpoint.endpoint_joint_zero hν D m hm)
  intro x hx amp ε hε τ hτ
  obtain ⟨v,hv,rfl⟩ := hx
  have hlim := endpoint_tendsto hν m (by omega) Y W hY hstat hkernel hWd hW v hv amp
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖realize m ((reference hν Y (W 0) v hv amp δ).state δ) -
        (realize m v + amp • realize m (W 1))‖ < ε/2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hlim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/2))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ := nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδτ,hclose⟩ := (hpos.and (hsmall.and hnear)).exists
  let ref := reference hν Y (W 0) v hv amp δ
  have hforce : ∀ t ∈ Icc (0 : ℝ) δ,
      (reachability D m E).Available
        (projection (m : ℝ) (realize m (field ref.force t))) := by
    intro t _
    exact force_available Y (W 0) amp δ t m hY (hWd 0 (by norm_num)) _ hAY hAZ
  obtain ⟨y, hreach, herror⟩ := PhysicalEndpointReplacement.exact_time_replacement
    D m hm hν.le E ref hδ (PhysicalEndpointExtension.extend (m : ℝ) Ψ) hΦ hc
    (hj _ (ref.state_mem_smoothStates m ⟨hδ.le,le_rfl⟩)) hforce (ε/2) (by positivity)
  have hs : ref.state 0 = v := reference_initial hν _ _ _ hv _ _
  rw [hs] at hreach
  refine ⟨δ,hδ,hδτ,y,hreach,?_⟩
  calc
    _ ≤ ‖y - realize m (ref.state δ)‖ +
        ‖realize m (ref.state δ) - (realize m v + amp • realize m (W 1))‖ := by
      simpa only [dist_eq_norm] using dist_triangle y (realize m (ref.state δ))
        (realize m v + amp • realize m (W 1))
    _ < ε := by
      change ‖realize m (ref.state δ) - _‖ < ε/2 at hclose
      linarith

/-- The transport principle applies to arbitrary real angular speeds,
including negative speeds and zero. All evolution and continuity data
in this theorem are supplied by the periodic Navier--Stokes construction. -/
theorem transport_available {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (E : Submodule ℝ SmoothField) :
    RotationInterface.TransportAvailable m
      (reachability (ConstructedSmoothEvolution.freeData ν hν) m E) := by
  intro Y W κ hY hstat hkernel hAY hAZ hWd hW
  apply available hν m hm E (κ • Y) W (solenoidalFields.smul_mem κ hY)
    (fun n => scaled_stationary κ Y n (hstat n))
    (fun n => scaled_kernel κ Y n (hkernel n)) _ hAZ hWd hW
  rw [map_smul]
  exact (reachability (ConstructedSmoothEvolution.freeData ν hν) m E).available_smul hAY κ

end ControlFoundations.TransportAvailability
