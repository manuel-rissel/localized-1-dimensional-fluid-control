module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Stress
public import Planar.InteriorProof.WallFlux
public import Planar.InteriorProof.WallTrace
public import Planar.InteriorProof.Trace

/-!
# The rigid-motion test for physical velocities

The zero boundary condition on the stream makes the first part of the
flux tangent. Angular speed is included in the rigid weight.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior.Tests
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ}
    (G : WallGeometry Ω) (u : tests dom D)

theorem area_rigid (p : Four) (t : WallParameter) :
    Transit.area (p.rigid (G.γ t.val)) (deriv G.γ t.val) = G.coeff p (G.b t) := by
  rw [G.velocity, ((p.smooth_eval.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    t.val (G.regular.differentiable (by simp) t.val).hasDerivAt).deriv, p.derivative]
  unfold Transit.area
  ring

theorem flux_boundary (p : Four) (t : WallParameter) :
    Transit.area (flux u p (G.γ t.val)) (deriv G.γ t.val) =
      Profile.sq (field u (G.γ t.val)) * G.coeff p (G.b t) := by
  have ha (a c : ℝ) (x y z : Plane) :
      Transit.area (a • x + c • y) z = a * Transit.area x z + c * Transit.area y z := by
    simp [Transit.area]
    ring
  rw [flux,ha,area_zero,area_rigid,mul_zero,zero_add]

theorem boundary_integral (hG : WallFlux Ω G.γ) (p : Four) :
    2 * pairing p (B u u) =
      ∫ t : WallParameter, Profile.sq (field u (G.γ t.val)) *
        G.coeff p (G.b t) ∂angularMeasure := by
  rw [pairing, ← integral_const_mul]
  refine Eq.trans ?_ ((hG _ (flux_smooth u p)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,curl_B_ae u u] with x hx he
    rw [flux_div u p _ hx,he]
  · exact integral_congr_ae (Filter.Eventually.of_forall (flux_boundary G u p))


/-- The rigid-motion identity for the genuine tangential velocity and inverse-curl
convection. All integrals on the wall are in angular coordinates. -/
theorem green (hG : WallFlux Ω G.γ) (p : Four) :
    2 * pairing p (B u u) = G.coeff p (traceForm G.b (τ G) u u) := by
  let A := (G.coeff p).toContinuousLinearMap
  rw [boundary_integral G u hG p,traceForm_self]
  change _ = A (∫ t, (τ G u t)^2 • G.b t ∂angularMeasure)
  rw [← A.integral_comp_comm (wall_integrable G.b (τ G u))]
  apply integral_congr_ae
  filter_upwards [trace_sq G u] with t ht
  rw [ht,map_smul,smul_eq_mul]
  rfl

end Planar.Interior.Tests
