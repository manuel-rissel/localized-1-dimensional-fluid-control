module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointScalar
public import ControlFoundations.AdjointPush
public import ControlFoundations.AdjointSpatialLie
public import FlowAnalysis.LinearizedVorticityCharacteristics

/-!
# Scalar curl of the transported test

For a solenoidal generator the physical curl of the one-form pushforward
is the scalar test transported by the same flow. This identifies the
test in the scalar pairing for both signs of time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointScalar

open FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace GlobalVectorCalculus PeriodicStationarity
open LinearizedVorticity LinearizedVorticityEvolution PeriodicForwardFlow
open LinearizedVorticityCharacteristics AdjointPush AdjointSpatial

theorem curl_lie (Y F : SmoothField) (hY : Y ∈ solenoidalFields) (x : Plane) :
    (curl (lie Y F) : Plane → ℝ) x = scalarTransport Y (curl F) x := by
  rw [lie_eq,map_add,Submodule.coe_add,Pi.add_apply,curl_apply,curl_apply]
  change planarCurl (planarGradient (crossEnergy Y F)) x +
    planarCurl (fun p => planarCurl F p • quarterTurn ((Y : Plane → Plane) p)) x = _
  rw [planarCurl_gradient (crossEnergy_contDiff (smooth Y) (smooth F)),
    planarCurl_smul_quarterTurn ((planarCurl_contDiff (smooth F)).differentiable (by simp) x)
      ((smooth Y).differentiable (by simp) x),hY x,mul_zero,zero_add,add_zero]
  rfl

theorem curl_push_hasDerivAt (Y F : SmoothField) (hY : Y ∈ solenoidalFields)
    (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => (curl (push Y s F) : Plane → ℝ) x)
      (-scalarTransport Y (curl (push Y t F)) x) t := by
  have he : GlobalBackgroundEvolution.timeDerivative (raw Y F) t =
      ((-lie Y (push Y t F) : SmoothField) : Plane → Plane) := by
    funext p
    exact (GlobalBackgroundEvolution.hasDerivAt_timeDerivative (raw Y F) (raw_contDiff Y F)
      t p).unique (push_deriv Y F t p)
  have hd := vorticity_hasDerivAt (raw Y F) (raw_contDiff Y F) t x
  rw [he, ← curl_apply,map_neg,Submodule.coe_neg,Pi.neg_apply,curl_lie _ _ hY] at hd
  exact hd

theorem curl_push_flow (Y F : SmoothField) (hY : Y ∈ solenoidalFields)
    (t : ℝ) (x : Plane) :
    (curl (push Y t F) : Plane → ℝ) (flow (field Y) t x) = (curl F : Plane → ℝ) x := by
  have hh (s : ℝ) :
      HasDerivAt (fun r => (curl (push Y r F) : Plane → ℝ) (flow (field Y) r x)) 0 s := by
    have hd := scalar_hasDerivAt_along_flow (field Y) (vorticity (raw Y F))
      (vorticity_joint_contDiff (raw Y F) (raw_contDiff Y F)) s x
    let p := flow (field Y) s x
    change HasDerivAt _ (deriv (fun r => (curl (push Y r F) : Plane → ℝ) p) s +
      scalarTransport Y (curl (push Y s F)) p) s at hd
    rw [(curl_push_hasDerivAt Y F hY s p).deriv,neg_add_cancel] at hd
    exact hd
  have hc := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  simpa only [push_zero,flow_zero] using hc

theorem curl_push (Y F : SmoothField) (hY : Y ∈ solenoidalFields) (t : ℝ) (x : Plane) :
    (curl (push Y t F) : Plane → ℝ) x = (curl F : Plane → ℝ) (flow (field Y) (-t) x) := by
  simpa only [flow_neg_right] using curl_push_flow Y F hY t (flow (field Y) (-t) x)

end ControlFoundations.AdjointScalar
