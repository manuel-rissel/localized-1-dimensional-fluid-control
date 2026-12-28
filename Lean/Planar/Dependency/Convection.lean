module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Profile
public import FlowAnalysis.PeriodicStationarity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The radial pressure gradient, including the origin -/
@[expose] public noncomputable section
namespace Planar.Dependency
open LocalizedBoundary.Spatial FlowAnalysis
open PhysicalStress (transport)
open PeriodicStationarity (planarGradient transport_eq_slices)
open TranslatedInteractions (translate fderiv_translate transport_translate)
open VortexTransport (fderiv_first_eq_deriv_slice fderiv_second_eq_deriv_slice)
open scoped ContDiff
set_option maxHeartbeats 1100000

/-- The paper's h(r) is g(r²) in the squared-radius coordinate of (2.1). -/
def pressure (g : ℝ → ℝ) (z x : Plane) : ℝ :=
  ∫ r in 0..Real.sqrt (Profile.sq (x-z)), r * g (r^2)^2

private theorem substitution {g : ℝ → ℝ} (hg : Continuous g) (z : Plane) :
    pressure g z = -translate z (Radial.radialPotential g 0 ∘ Profile.sq) := by
  funext x
  let q := Profile.sq (x-z)
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.sqrt q)
    (f := fun r => r^2) (f' := fun r => 2*r) (g := fun u => g u ^ 2)
    (fun r _ => by simpa using (hasDerivAt_pow 2 r)) (by fun_prop) (hg.pow 2)
  simp only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),Real.sq_sqrt hq] at h
  change (∫ r in 0..Real.sqrt q, r * g (r^2)^2) =
    -((1/2:ℝ) * ∫ r in q..0, g r ^ 2)
  rw [intervalIntegral.integral_symm 0 q,← h,mul_neg,neg_neg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

/-- Radial convection with the pressure normalized to vanish at z. -/
theorem radial_pressure_identity {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z x : Plane) :
    transport (Profile.atCentre g z) (Profile.atCentre g z) x =
      (-(g (Profile.sq (x-z)))^2) • (x-z) ∧
    transport (Profile.atCentre g z) (Profile.atCentre g z) x =
      -planarGradient (pressure g z) x := by
  have he : Profile.atCentre g z = translate z (Profile.spin g) := by
    funext y
    rw [Profile.atCentre,translate,sub_eq_add_neg]
  have hD := hg.differentiable (by simp)
  rw [he,transport_translate]
  change transport (Profile.spin g) (Profile.spin g) (x-z) = _ ∧
    transport (Profile.spin g) (Profile.spin g) (x-z) = _
  rw [transport_eq_slices ((Profile.smooth_spin hg).differentiable (by simp) (x-z))]
  constructor
  · refine Eq.trans (Radial.radial_convection (x := (x-z).1) (y := (x-z).2)
        (hD (Profile.sq (x-z)))) ?_
    exact Prod.ext rfl rfl
  let p := Radial.radialPotential g 0 ∘ Profile.sq
  have hp : DifferentiableAt ℝ p (x-z) :=
    (Radial.radialPotential_hasDerivAt hg.continuous 0 _).differentiableAt.comp _
      ((differentiableAt_fst.pow 2).add (differentiableAt_snd.pow 2))
  rw [substitution hg.continuous,planarGradient,fderiv_neg,fderiv_translate,
    neg_apply,neg_apply,
    fderiv_first_eq_deriv_slice hp,fderiv_second_eq_deriv_slice hp]
  simpa only [Profile.spin,Profile.sq,Radial.radialX,Radial.radialY,p,Function.comp_apply,
    Prod.neg_mk,neg_neg] using
      Radial.radial_convection_is_gradient hD 0 (x-z).1 (x-z).2

theorem summands_are_gradients {a : ℝ} (ha : 0 < a) :
    (transport (outer a) (outer a) = -planarGradient (pressure (Profile.coreCut (2*a) (5*a/2)) 0)) ∧
    (transport (middle a) (middle a) =
      -planarGradient (pressure (Profile.coreCut (a/20) (a/10)) (Profile.c a))) ∧
    (transport (seed a) (seed a) =
      -planarGradient (pressure (Cutoff.seedCoefficient (a/1000)) (Profile.p a))) := by
  exact ⟨funext fun x => (radial_pressure_identity (Profile.smooth_core (by positivity : 0 < 2*a)
      (by linarith : 2*a < 5*a/2)) 0 x).2,
    funext fun x => (radial_pressure_identity (Profile.smooth_core (by positivity : 0 < a/20)
      (by linarith : a/20 < a/10)) (Profile.c a) x).2,
    funext fun x => (radial_pressure_identity (Cutoff.seedCoefficient_contDiff (a/1000)) (Profile.p a) x).2⟩

end Planar.Dependency
