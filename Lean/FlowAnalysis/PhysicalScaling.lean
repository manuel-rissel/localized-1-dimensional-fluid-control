module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalQuadratic
public import FlowAnalysis.ViscousProfiles

@[expose] public section

/-!
# Exact physical Navier--Stokes rescaling with genuine time derivatives

Spatial inputs are actual smooth real periodic fields. Convection is formed
from their actual Frechet derivatives and Leray projection, and viscosity
is the actual negative Laplacian. The temporal statements use HasDerivAt
for the genuine Sobolev realizations of these fields and the chain rule.

The identities prove the exact rescaled residual. They do not assert
existence of solutions, a Sobolev energy inequality, or a singular limit.
No globally bounded convection or Laplacian on one Sobolev space is used.
-/

noncomputable section

namespace FlowAnalysis.PhysicalScaling

open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev MixedLinearity
open PhysicalQuadratic ViscousProfiles

abbrev Plane := ℝ × ℝ

def scaledField (c : ℝ) (U v : Plane → Plane) (p : Plane) : Plane :=
  c • U p + v p

theorem scaledField_contDiff {U v : Plane → Plane}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledField c U v) := (contDiff_const.fun_smul hU).add hv

theorem scaledField_periodic {U v : Plane → Plane}
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c : ℝ) (p : Plane) (n : Lattice) :
    scaledField c U v (p + shift 1 n) = scaledField c U v p := by
  simp only [scaledField, hUp, hvp]

theorem planarSobolev_scaledField (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c : ℝ) :
    planarSobolev m (scaledField c U v) (scaledField_contDiff hU hv c)
      (scaledField_periodic hUp hvp c) =
      c • planarSobolev m U hU hUp + planarSobolev m v hv hvp := by
  unfold scaledField
  rw [planarSobolev_add m (fun p => c • U p) v (contDiff_const.fun_smul hU) hv
    (fun p n => congrArg (fun w : Plane => c • w) (hUp p n)) hvp,
    planarSobolev_smul m U hU hUp c]

theorem viscousSobolev_scaledField (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c : ℝ) :
    viscousSobolev m (scaledField c U v) (scaledField_contDiff hU hv c)
      (scaledField_periodic hUp hvp c) =
      c • viscousSobolev m U hU hUp + viscousSobolev m v hv hvp := by
  unfold scaledField
  rw [viscousSobolev_add m (fun p => c • U p) v (contDiff_const.fun_smul hU) hv
    (fun p n => congrArg (fun w : Plane => c • w) (hUp p n)) hvp,
    viscousSobolev_smul m U hU hUp c]

theorem selfConvection_scaledField (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (c : ℝ) :
    selfConvection m (scaledField c U v) (scaledField_contDiff hU hv c)
      (scaledField_periodic hUp hvp c) =
      c ^ 2 • selfConvection m U hU hUp +
        c • projectedMixed m U v hU hv hUp hvp + selfConvection m v hv hvp := by
  unfold scaledField
  rw [selfConvection_add m (fun p => c • U p) v (contDiff_const.fun_smul hU) hv
    (fun p n => congrArg (fun w : Plane => c • w) (hUp p n)) hvp,
    selfConvection_smul m U hU hUp c, projectedMixed_smul_left m U v hU hv hUp hvp c]

/-- The usual Leray-form residual with a supplied time-derivative vector.
On solenoidal fields the actual negative Laplacian is the Stokes term,
as proved by projection_viscousSobolev. Later theorems identify the
supplied temporal vector with an actual time derivative. -/
def navierStokesResidual (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (udot f : Sobolev (m : ℝ)) (ν : ℝ) : Sobolev (m : ℝ) :=
  udot + ν • viscousSobolev m u hu hp + selfConvection m u hu hp - f

/-- The actual auxiliary force at one rescaled time. Its background
derivative is a supplied Sobolev vector until the temporal theorem. -/
def scaledAuxiliaryForce (m : ℕ) (U : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (Udot g : Sobolev (m : ℝ)) (δ ν : ℝ) : Sobolev (m : ℝ) :=
  (δ⁻¹) ^ 2 • (Udot + selfConvection m U hU hUp) +
    δ⁻¹ • (ν • viscousSobolev m U hU hUp + g)

def perturbationResidual (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (vdot g : Sobolev (m : ℝ)) (δ ν : ℝ) : Sobolev (m : ℝ) :=
  vdot + projectedMixed m U v hU hv hUp hvp +
    δ • (ν • viscousSobolev m v hv hvp) + δ • selfConvection m v hv hvp - g

/-- Exact residual identity for the actual physical differential operators.
This algebraic theorem makes no assertion that the supplied vectors are
time derivatives; that identification is proved below from HasDerivAt. -/
theorem physical_scaled_residual (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (Udot vdot g : Sobolev (m : ℝ)) (δ ν : ℝ) (hδ : δ ≠ 0) :
    navierStokesResidual m (scaledField δ⁻¹ U v) (scaledField_contDiff hU hv δ⁻¹)
      (scaledField_periodic hUp hvp δ⁻¹) ((δ⁻¹) ^ 2 • Udot + δ⁻¹ • vdot)
      (scaledAuxiliaryForce m U hU hUp Udot g δ ν) ν =
      δ⁻¹ • perturbationResidual m U v hU hv hUp hvp vdot g δ ν := by
  unfold navierStokesResidual scaledAuxiliaryForce perturbationResidual
  rw [viscousSobolev_scaledField m U v hU hv hUp hvp δ⁻¹,
    selfConvection_scaledField m U v hU hv hUp hvp δ⁻¹]
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  module

/-- Rescaling time and amplitude for actual normed-space curves. -/
theorem hasDerivAt_rescaledCurve
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U v : ℝ → X} {Udot vdot : X} {r δ : ℝ} (hδ : δ ≠ 0)
    (hU : HasDerivAt U Udot r) (hv : HasDerivAt v vdot r) :
    HasDerivAt (fun t => δ⁻¹ • U (t / δ) + v (t / δ))
      ((δ⁻¹) ^ 2 • Udot + δ⁻¹ • vdot) (δ * r) := by
  have hr : r = (δ * r) / δ := by field_simp
  have ht : HasDerivAt (fun t : ℝ => t / δ) δ⁻¹ (δ * r) := by
    simpa only [id_eq, one_div] using (hasDerivAt_id (δ * r)).div_const δ
  have h₁ := (hU.scomp_of_eq (δ * r) ht hr).const_smul δ⁻¹
  have h₂ := hv.scomp_of_eq (δ * r) ht hr
  simpa only [Function.comp_def, Pi.smul_apply, smul_smul, pow_two] using h₁.fun_add h₂

def timeRescaledField (U v : ℝ → Plane → Plane) (δ t : ℝ) : Plane → Plane :=
  scaledField δ⁻¹ (U (t / δ)) (v (t / δ))

theorem timeRescaledField_contDiff {U v : ℝ → Plane → Plane}
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t)) (δ t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (timeRescaledField U v δ t) :=
  scaledField_contDiff (hU (t / δ)) (hv (t / δ)) δ⁻¹

theorem timeRescaledField_periodic {U v : ℝ → Plane → Plane}
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) (δ t : ℝ) (p : Plane) (n : Lattice) :
    timeRescaledField U v δ t (p + shift 1 n) = timeRescaledField U v δ t p :=
  scaledField_periodic (hUp (t / δ)) (hvp (t / δ)) δ⁻¹ p n

def timeRescaledSobolev (m : ℕ) (U v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) (δ t : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (timeRescaledField U v δ t) (timeRescaledField_contDiff hU hv δ t)
    (timeRescaledField_periodic hUp hvp δ t)

theorem timeRescaledSobolev_eq (m : ℕ) (U v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p) (δ t : ℝ) :
    timeRescaledSobolev m U v hU hv hUp hvp δ t =
      δ⁻¹ • planarSobolev m (U (t / δ)) (hU (t / δ)) (hUp (t / δ)) +
        planarSobolev m (v (t / δ)) (hv (t / δ)) (hvp (t / δ)) :=
  planarSobolev_scaledField m (U (t / δ)) (v (t / δ))
    (hU (t / δ)) (hv (t / δ)) (hUp (t / δ)) (hvp (t / δ)) δ⁻¹

/-- The actual Sobolev realization of the physical rescaled field has the
claimed time derivative whenever the two original Sobolev curves do. -/
theorem physical_time_rescaled_hasDerivAt (m : ℕ) (U v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (Udot vdot : Sobolev (m : ℝ)) (δ r : ℝ) (hδ : δ ≠ 0)
    (hUd : HasDerivAt (fun t => planarSobolev m (U t) (hU t) (hUp t)) Udot r)
    (hvd : HasDerivAt (fun t => planarSobolev m (v t) (hv t) (hvp t)) vdot r) :
    HasDerivAt (timeRescaledSobolev m U v hU hv hUp hvp δ)
      ((δ⁻¹) ^ 2 • Udot + δ⁻¹ • vdot) (δ * r) := by
  have heq : timeRescaledSobolev m U v hU hv hUp hvp δ =
      fun t => δ⁻¹ • planarSobolev m (U (t / δ)) (hU (t / δ)) (hUp (t / δ)) +
        planarSobolev m (v (t / δ)) (hv (t / δ)) (hvp (t / δ)) := by
    funext t
    exact timeRescaledSobolev_eq m U v hU hv hUp hvp δ t
  rw [heq]
  exact hasDerivAt_rescaledCurve
    (U := fun t => planarSobolev m (U t) (hU t) (hUp t))
    (v := fun t => planarSobolev m (v t) (hv t) (hvp t))
    (Udot := Udot) (vdot := vdot) (r := r) (δ := δ) hδ hUd hvd

/-- The exact rescaling formula with the genuine temporal derivative of
the genuine Sobolev curve, at physical time delta*r. All derivative inputs
refer to the original, independently defined Sobolev curves. -/
theorem physical_time_rescaled_residual (m : ℕ) (U v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (Udot vdot g : Sobolev (m : ℝ)) (δ ν r : ℝ) (hδ : δ ≠ 0)
    (hUd : HasDerivAt (fun t => planarSobolev m (U t) (hU t) (hUp t)) Udot r)
    (hvd : HasDerivAt (fun t => planarSobolev m (v t) (hv t) (hvp t)) vdot r) :
    navierStokesResidual m (timeRescaledField U v δ (δ * r))
      (timeRescaledField_contDiff hU hv δ (δ * r))
      (timeRescaledField_periodic hUp hvp δ (δ * r))
      (deriv (timeRescaledSobolev m U v hU hv hUp hvp δ) (δ * r))
      (scaledAuxiliaryForce m (U r) (hU r) (hUp r) Udot g δ ν) ν =
      δ⁻¹ • perturbationResidual m (U r) (v r) (hU r) (hv r) (hUp r) (hvp r)
        vdot g δ ν := by
  rw [(physical_time_rescaled_hasDerivAt m U v hU hv hUp hvp
    Udot vdot δ r hδ hUd hvd).deriv]
  have hr : (δ * r) / δ = r := by field_simp
  simp only [timeRescaledField, hr]
  exact physical_scaled_residual m (U r) (v r) (hU r) (hv r) (hUp r) (hvp r)
    Udot vdot g δ ν hδ

end FlowAnalysis.PhysicalScaling
