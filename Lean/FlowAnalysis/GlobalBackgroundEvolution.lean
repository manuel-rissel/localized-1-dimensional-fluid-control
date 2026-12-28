module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalBackgroundForces

@[expose] public section

/-!
# Genuine time derivatives of the localized global background

The background force uses the actual time derivative of H. Its spatial
support is derived from a common closed support set for H at all times.
The genuine bounded mean map differentiates constant means, proving zero
mean for the force. Finally, the actual Helmholtz decomposition and a
genuine Sobolev time derivative of H give the projected Euler equation
for U by the continuous-linear-map chain rule.
-/

noncomputable section

namespace FlowAnalysis.GlobalBackgroundEvolution

open Set Filter
open scoped Topology
open PhysicalStress Periodization PeriodicStationarity ViscousProfiles GlobalVectorCalculus
open GlobalBackgroundForces TorusFourier FourierLeray TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens CoreTransportSobolev PhysicalQuadratic ActuatorMean LocalTorusForcing

abbrev Plane := ℝ × ℝ

/-- The actual Frechet derivative in the time direction. -/
def timeDerivative (H : ℝ → Plane → Plane) (t : ℝ) (p : Plane) : Plane :=
  fderiv ℝ (Function.uncurry H) (t, p) (1, 0)

theorem slice_contDiff (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (H t) :=
  hH.comp (contDiff_const.prodMk contDiff_id)

theorem timeDerivative_contDiff (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (timeDerivative H t) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry H)) :=
    hH.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × Plane)).contDiff.comp hD).comp
    (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_timeDerivative (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => H s p) (timeDerivative H t p) t := by
  have hcurve : HasDerivAt (fun s : ℝ => (s, p)) ((1, 0) : ℝ × Plane) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  exact (hH.differentiable (by simp) (t, p)).hasFDerivAt.comp_hasDerivAt t hcurve

theorem timeDerivative_eq_deriv (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (t : ℝ) (p : Plane) :
    timeDerivative H t p = deriv (fun s => H s p) t :=
  (hasDerivAt_timeDerivative H hH t p).deriv.symm

theorem timeDerivative_periodic (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ t p n, H t (p + shift 1 n) = H t p) (t : ℝ) (p : Plane) (n : Lattice) :
    timeDerivative H t (p + shift 1 n) = timeDerivative H t p := by
  rw [timeDerivative_eq_deriv H hH, timeDerivative_eq_deriv H hH]
  congr 1
  exact funext (fun s => hp s p n)

/-- A common spatial support for H forces the actual time derivative to
have the same support; its localization is not an additional premise. -/
theorem timeDerivative_tsupport_subset (H : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (K : Set Plane) (hK : IsClosed K) (hs : ∀ s, tsupport (H s) ⊆ K) (t : ℝ) :
    tsupport (timeDerivative H t) ⊆ K := by
  apply closure_minimal _ hK
  intro p hp
  by_contra hn
  have heq : (fun s => H s p) = fun _ => (0 : Plane) := by
    funext s
    exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs s h))
  apply hp
  rw [timeDerivative_eq_deriv H hH, heq, deriv_const]

/-- The true Sobolev mean is bounded by one in every Sobolev order. -/
def meanCLM (s : ℝ) : Sobolev s →L[ℝ] Coefficient :=
  (meanLinear s).mkContinuous 1 (fun u => by
    simpa only [one_mul, meanLinear_apply] using mean_norm_le s u)

@[simp] theorem meanCLM_apply (s : ℝ) (u : Sobolev s) : meanCLM s u = mean u.1 := rfl

theorem mean_derivative_zero_of_constant_mean (s : ℝ)
    {u : ℝ → Sobolev s} {udot : Sobolev s} {t : ℝ} {c : Coefficient}
    (ht : HasDerivAt u udot t) (hmean : ∀ r, mean (u r).1 = c) : mean udot.1 = 0 := by
  have hd := (meanCLM s).hasFDerivAt.comp_hasDerivAt t ht
  have heq : (fun r => meanCLM s (u r)) = fun _ => c := funext hmean
  change HasDerivAt (fun r => meanCLM s (u r)) (meanCLM s udot) t at hd
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const t c)

def backgroundForce (H U : ℝ → Plane → Plane) (t : ℝ) : Plane → Plane :=
  eulerForce (timeDerivative H t) (U t)

theorem backgroundForce_contDiff (H U : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (backgroundForce H U t) :=
  eulerForce_contDiff (timeDerivative_contDiff H hH t) (hU t)

theorem backgroundForce_periodic (H U : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hHp : ∀ t p n, H t (p + shift 1 n) = H t p)
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (t : ℝ) (p : Plane) (n : Lattice) :
    backgroundForce H U t (p + shift 1 n) = backgroundForce H U t p :=
  eulerForce_periodic (timeDerivative_periodic H hH hHp t) (hUp t) p n

theorem backgroundForce_quotient_tsupport_subset
    (H U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hHp : ∀ t p n, H t (p + shift 1 n) = H t p)
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hdecomp : ∀ t, U t = fun p => H t p + planarGradient (γ t) p)
    (K : Set Torus) (hK : IsClosed K) (hs : ∀ t, tsupport (H t) ⊆ toTorus ⁻¹' K)
    (t : ℝ) :
    tsupport (vectorContinuous (ofPeriodicPlanar (backgroundForce H U t)
      (backgroundForce_contDiff H U hH hU t) (backgroundForce_periodic H U hH hHp hUp t))) ⊆ K :=
  eulerForce_quotient_tsupport_subset _ _ _ _ (timeDerivative_contDiff H hH t) (hU t)
    (slice_contDiff H hH t) (hγ t) (timeDerivative_periodic H hH hHp t) (hUp t)
    (hdecomp t) K hK (hs t)
    (timeDerivative_tsupport_subset H hH _ (hK.preimage toTorus_continuous) hs t)

/-- The force has genuine zero mean because the actual background mean
is constant and the solenoidal convection has zero mean. -/
theorem backgroundForce_mean_zero (m : ℕ) (H U : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hHp : ∀ t p n, H t (p + shift 1 n) = H t p)
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hdiv : ∀ t p, divergence (U t) p = 0) (t : ℝ) {c : Coefficient}
    (ht : HasDerivAt (fun s => planarSobolev m (H s) (slice_contDiff H hH s) (hHp s))
      (planarSobolev m (timeDerivative H t) (timeDerivative_contDiff H hH t)
        (timeDerivative_periodic H hH hHp t)) t)
    (hmean : ∀ s, mean (planarSobolev m (H s) (slice_contDiff H hH s) (hHp s)).1 = c) :
    mean (planarSobolev m (backgroundForce H U t)
      (backgroundForce_contDiff H U hH hU t) (backgroundForce_periodic H U hH hHp hUp t)).1 = 0 :=
  eulerForce_mean_zero m _ _ (timeDerivative_contDiff H hH t) (hU t)
    (timeDerivative_periodic H hH hHp t) (hUp t) (hdiv t)
    (mean_derivative_zero_of_constant_mean (m : ℝ) ht hmean)

/-- Applying the genuine Leray continuous linear map to the genuine
Sobolev derivative of H gives the actual projected Euler equation for U.
There is no supplied projected evolution equation in the assumptions. -/
theorem backgroundForce_hasDerivAt_projected_euler (m : ℕ)
    (H U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hHp : ∀ t p n, H t (p + shift 1 n) = H t p)
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hγp : ∀ t p n, γ t (p + shift 1 n) = γ t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hdecomp : ∀ t, U t = fun p => H t p + planarGradient (γ t) p) (t : ℝ)
    (ht : HasDerivAt (fun s => planarSobolev m (H s) (slice_contDiff H hH s) (hHp s))
      (planarSobolev m (timeDerivative H t) (timeDerivative_contDiff H hH t)
        (timeDerivative_periodic H hH hHp t)) t) :
    HasDerivAt (fun s => planarSobolev m (U s) (hU s) (hUp s))
      (projection (m : ℝ) (planarSobolev m (backgroundForce H U t)
        (backgroundForce_contDiff H U hH hU t) (backgroundForce_periodic H U hH hHp hUp t)) -
        selfConvection m (U t) (hU t) (hUp t)) t := by
  have hd := ((projection (m : ℝ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ht
  have heq : (fun s => projection (m : ℝ)
      (planarSobolev m (H s) (slice_contDiff H hH s) (hHp s))) =
      fun s => planarSobolev m (U s) (hU s) (hUp s) := by
    funext s
    exact projection_eq_of_gradient_decomposition m (U s) (H s) (γ s)
      (hU s) (slice_contDiff H hH s) (hγ s) (hUp s) (hHp s) (hγp s) (hdiv s) (hdecomp s)
  change HasDerivAt (fun s => projection (m : ℝ)
    (planarSobolev m (H s) (slice_contDiff H hH s) (hHp s)))
    (projection (m : ℝ) (planarSobolev m (timeDerivative H t)
      (timeDerivative_contDiff H hH t) (timeDerivative_periodic H hH hHp t))) t at hd
  rw [heq] at hd
  have hf := projection_eulerForce m (timeDerivative H t) (U t)
    (timeDerivative_contDiff H hH t) (hU t) (timeDerivative_periodic H hH hHp t) (hUp t)
  change projection (m : ℝ) (planarSobolev m (backgroundForce H U t)
      (backgroundForce_contDiff H U hH hU t) (backgroundForce_periodic H U hH hHp hUp t)) =
    projection (m : ℝ) (planarSobolev m (timeDerivative H t)
      (timeDerivative_contDiff H hH t) (timeDerivative_periodic H hH hHp t)) +
      selfConvection m (U t) (hU t) (hUp t) at hf
  rw [hf, add_sub_cancel_right]
  exact hd

end FlowAnalysis.GlobalBackgroundEvolution
