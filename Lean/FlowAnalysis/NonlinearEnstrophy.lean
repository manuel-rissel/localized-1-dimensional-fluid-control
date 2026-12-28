module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.RealCurl
public import FlowAnalysis.PhysicalMeanDerivative
public import FlowAnalysis.PhysicalEnergyEvolution

@[expose] public section

/-!
# Two-dimensional nonlinear enstrophy cancellation

The identities concern actual smooth periodic vector fields and their
Fréchet derivatives. The nonlinear curl is scalar vorticity transport.
For a solenoidal velocity, its convection is orthogonal in actual L2 to
its negative Laplacian. Both cancellations follow from periodic integration
by parts; neither is supplied as a Galerkin or evolution assumption.
-/

noncomputable section

namespace FlowAnalysis.NonlinearEnstrophy

open Set MeasureTheory Periodization PhysicalStress PeriodicStationarity
open GlobalVectorCalculus LinearizedVorticity ViscousProfiles CoreTransportSobolev
open PhysicalEnergy PhysicalMeanDerivative PhysicalQuadratic
open TorusFourier TorusSobolev FourierLeray SobolevLens TorusSolenoidal

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- In two dimensions the curl of self-advection is scalar vorticity advection. -/
theorem curl_transport_self (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hdiv : ∀ p, divergence u p = 0) (p : Plane) :
    planarCurl (transport u u) p = scalarTransport u (planarCurl u) p := by
  have h := planarCurl_physicalMixed_of_solenoidal hu hu hdiv hdiv p
  change planarCurl (fun q => transport u u q + transport u u q) p = _ at h
  rw [planarCurl_add (transport_contDiff hu hu) (transport_contDiff hu hu)] at h
  linarith

/-- Every smooth transported scalar has zero transport contribution to its energy. -/
theorem scalar_transport_energy_integral_zero (u : Plane → Plane) (f : Plane → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hfp : ∀ p n, f (p + shift 1 n) = f p)
    (hdiv : ∀ p, divergence u p = 0) :
    (∫ p in unitCell, scalarTransport u f p * f p) = 0 := by
  have hz := scalar_transport_integral_zero u (fun p => f p ^ 2) hu (hf.pow 2)
    hup (fun p n => by rw [hfp]) hdiv
  have he : (fun p => fderiv ℝ (fun q => f q ^ 2) p (u p)) =
      fun p => 2 * (scalarTransport u f p * f p) := by
    funext p
    change scalarTransport u (fun q => f q ^ 2) p = _
    rw [scalarTransport_coordinates, scalarTransport_coordinates,
      directional_square (hf.differentiable (by simp) p),
      directional_square (hf.differentiable (by simp) p)]
    ring
  rw [he, integral_const_mul] at hz
  change 2 * (∫ p in unitCell, scalarTransport u f p * f p) = 0 at hz
  linarith

/-- The physical vorticity has zero nonlinear contribution to enstrophy. -/
theorem curl_transport_energy_integral_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) :
    (∫ p in unitCell, planarCurl (transport u u) p * planarCurl u p) = 0 := by
  simp_rw [curl_transport_self u hu hdiv]
  exact scalar_transport_energy_integral_zero u (planarCurl u) hu
    (planarCurl_contDiff hu) hp (planarCurl_periodic hp) hdiv

/-- The solenoidal negative Laplacian is the rotated gradient of vorticity. -/
theorem negativeLaplacian_eq_rotated_curl (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hdiv : ∀ p, divergence u p = 0) (p : Plane) :
    negativeLaplacian u p = -quarterTurn (planarGradient (planarCurl u) p) := by
  have h := negativeLaplacian_add_gradient_divergence hu p
  have hz : planarGradient (divergence u) p = 0 := by
    rw [show divergence u = fun _ => 0 from funext hdiv]
    simp only [planarGradient, fderiv_const_apply, zero_apply]
    rfl
  simpa only [hz, add_zero] using h

/-- Decomposition of the Stokes pairing into two scalar transport terms. -/
theorem transport_stokes_pointwise (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hdiv : ∀ p, divergence u p = 0) (p : Plane) :
    dot (transport u u p) (negativeLaplacian u p) =
      scalarTransport (negativeLaplacian u) (kineticEnergy u) p -
        scalarTransport u (planarCurl u) p * planarCurl u p := by
  rw [transport_self_eq_gradient_curl (hu.differentiable (by simp) p),
    scalarTransport_coordinates, scalarTransport_coordinates,
    negativeLaplacian_eq_rotated_curl u hu hdiv]
  simp only [dot, planarGradient, quarterTurn, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    neg_neg, directional]
  ring

/-- The unprojected nonlinear field is orthogonal to the negative Laplacian. -/
theorem transport_stokes_integral_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) :
    (∫ p in unitCell, dot (transport u u p) (negativeLaplacian u p)) = 0 := by
  have h1 := scalar_transport_integral_zero (negativeLaplacian u) (kineticEnergy u)
    (negativeLaplacian_contDiff hu) (kineticEnergy_contDiff hu)
    (negativeLaplacian_periodic hp) (kineticEnergy_periodic hp)
    (negativeLaplacian_divergence u hu hp hdiv)
  have h2 := scalar_transport_energy_integral_zero u (planarCurl u) hu
    (planarCurl_contDiff hu) hp (planarCurl_periodic hp) hdiv
  have hi1 : IntegrableOn (scalarTransport (negativeLaplacian u) (kineticEnergy u)) unitCell :=
    (scalarTransport_contDiff (negativeLaplacian_contDiff hu)
      (kineticEnergy_contDiff hu)).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun p => scalarTransport u (planarCurl u) p * planarCurl u p) unitCell :=
    ((scalarTransport_contDiff hu (planarCurl_contDiff hu)).mul
      (planarCurl_contDiff hu)).continuous.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [transport_stokes_pointwise u hu hdiv]
  rw [integral_sub hi1 hi2, h2, sub_zero]
  exact h1

/-- The same cancellation holds in the actual complex L2 realization. -/
theorem transport_stokes_inner_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) :
    inner ℂ (physicalL2 (transport u u) (transport_contDiff hu hu) (transport_periodic hp hp))
      (physicalL2 (negativeLaplacian u) (negativeLaplacian_contDiff hu)
        (negativeLaplacian_periodic hp)) = 0 := by
  rw [physicalL2_inner, transport_stokes_integral_zero u hu hp hdiv, Complex.ofReal_zero]

/-- Leray preserves the cancellation because the Stokes test field is solenoidal. -/
theorem selfConvection_stokes_inner_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, divergence u p = 0) :
    inner ℂ (selfConvection m u hu hp).val (viscousSobolev m u hu hp).val = 0 := by
  change inner ℂ
    (leray (physicalL2 (transport u u) (transport_contDiff hu hu) (transport_periodic hp hp)))
    (physicalL2 (negativeLaplacian u) (negativeLaplacian_contDiff hu)
      (negativeLaplacian_periodic hp)) = 0
  rw [leray_self_adjoint, leray_ofPeriodicPlanar_of_divergence_zero (negativeLaplacian u)
    (negativeLaplacian_contDiff hu) (negativeLaplacian_periodic hp)
    (negativeLaplacian_divergence u hu hp hdiv)]
  exact transport_stokes_inner_zero u hu hp hdiv

end FlowAnalysis.NonlinearEnstrophy
