module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Cell
public import Planar.Dependency.Geometry
public import FlowAnalysis.NonlinearEnstrophy

/-! # Steady circular components in both charts of the three-vortex construction -/
@[expose] public noncomputable section
namespace Planar.Dependency
open LocalizedBoundary.Spatial FlowAnalysis
open PhysicalStress (transport)
open PeriodicStationarity (planarGradient)
open TranslatedInteractions (translate fderiv_translate)
open VortexTransport (fderiv_first_eq_deriv_slice fderiv_second_eq_deriv_slice)
open GlobalVectorCalculus (planarCurl)
open ControlFoundations.RadialCutoffs (rho_contDiff)
open scoped ContDiff
set_option maxHeartbeats 1300000

/-- The radial convective force has zero curl, including at the origin.
The potential uses the squared radius as its argument. -/
private theorem radial_force_curl {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z x : Plane) :
    planarCurl (fun y => (-(g (Profile.sq (y-z)))^2) • (y-z)) x = 0 := by
  let p := Radial.radialPotential g 0 ∘ Profile.sq
  have h : ContDiff ℝ ∞ (Radial.radialPotential g 0) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (Radial.radialPotential_hasDerivAt hg.continuous 0 t).differentiableAt,?_⟩
    rw [show deriv (Radial.radialPotential g 0) = fun t => -(g t)^2 / 2 from
      funext fun t => (Radial.radialPotential_hasDerivAt hg.continuous 0 t).deriv]
    exact (hg.pow 2).neg.div_const 2
  have hp : ContDiff ℝ ∞ p := h.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  have he : (fun y => (-(g (Profile.sq (y-z)))^2) • (y-z)) = planarGradient (translate z p) := by
    funext y
    have hd := hp.differentiable (by simp) (y-z)
    rw [planarGradient,fderiv_translate,fderiv_first_eq_deriv_slice hd,
      fderiv_second_eq_deriv_slice hd]
    exact Prod.ext (Radial.radialPotential_hasDerivAt_x hg.continuous 0 _ _).deriv.symm
      (Radial.radialPotential_hasDerivAt_y hg.continuous 0 _ _).deriv.symm
  rw [he]
  exact GlobalVectorCalculus.planarCurl_gradient (TranslatedInteractions.translate_contDiff z hp) x

/-- Steadiness of a circular vortex in vorticity form. -/
theorem steady_at_centre {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z x : Plane) :
    fderiv ℝ (planarCurl (Profile.atCentre g z)) x (Profile.atCentre g z x) = 0 := by
  let u := Profile.atCentre g z
  have h : transport u u = fun y => (-(g (Profile.sq (y-z)))^2) • (y-z) :=
    funext fun y => (radial_pressure_identity hg z y).1
  change LinearizedVorticity.scalarTransport u (planarCurl u) x = 0
  rw [← NonlinearEnstrophy.curl_transport_self u (Profile.smooth_at hg z) (Profile.div_at hg z),h]
  exact radial_force_curl hg z x

/-- The two physical components, the two corresponding unit-period
components and their shared seed all meet the steady-flow hypothesis. -/
theorem summands_steady {a : ℝ} (ha : 0 < a) :
    (∀ x, fderiv ℝ (planarCurl (outer a)) x (outer a x) = 0) ∧
    (∀ x, fderiv ℝ (planarCurl (middle a)) x (middle a x) = 0) ∧
    (∀ x, fderiv ℝ (planarCurl (seed a)) x (seed a x) = 0) ∧
    (∀ x, fderiv ℝ (planarCurl (cellOuter a)) x (cellOuter a x) = 0) ∧
    (∀ x, fderiv ℝ (planarCurl (cellMiddle a)) x (cellMiddle a x) = 0) :=
  ⟨steady_at_centre (Profile.smooth_core (by positivity : 0 < 2*a) (by linarith : 2*a < 5*a/2)) 0,
   steady_at_centre (Profile.smooth_core (by positivity : 0 < a/20) (by linarith : a/20 < a/10))
      (Profile.c a),
   steady_at_centre (Cutoff.seedCoefficient_contDiff (a/1000)) (Profile.p a),
   steady_at_centre (rho_contDiff true (by positivity : 0 < a/2)) 0,
   steady_at_centre (rho_contDiff false (by positivity : 0 < a/50)) (Profile.c a)⟩

end Planar.Dependency
