module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolevFamily

@[expose] public section

/-!
# The localized background Euler equation from physical smoothness alone

`SmoothSobolevFamily` constructs an H^m time derivative from the joint
smoothness of a periodic physical source. Applying that construction to
the background force gives its zero mean and full projected Euler equation.
-/

noncomputable section

namespace FlowAnalysis.SmoothBackgroundEvolution

open PhysicalStress Periodization LocalTorusForcing TorusFourier FourierLeray TorusSobolev
open CoreTransportSobolev PhysicalQuadratic GlobalBackgroundEvolution
open GlobalBackgroundForces SmoothSobolevFamily

abbrev Plane := ℝ × ℝ

/-- Constant physical-source mean forces the actual manufactured background
force to have zero mean. Sobolev differentiability is derived, not supplied. -/
theorem backgroundForce_mean_zero (m : ℕ) (H U : ℝ → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hHp : ∀ t p k, H t (p + shift 1 k) = H t p)
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hdiv : ∀ t p, divergence (U t) p = 0) (t : ℝ) {c : Coefficient}
    (hmean : ∀ s, mean (planarSobolev m (H s) (slice_contDiff H hH s) (hHp s)).1 = c) :
    mean (planarSobolev m (backgroundForce H U t)
      (backgroundForce_contDiff H U hH hU t)
      (backgroundForce_periodic H U hH hHp hUp t)).1 = 0 :=
  GlobalBackgroundEvolution.backgroundForce_mean_zero m H U hH hU hHp hUp hdiv t
    (hasDerivAt_planarSobolev m H hH hHp t) hmean

/-- The physical Helmholtz decomposition and joint smooth source yield the
actual H^m Euler evolution, including its time derivative. -/
theorem backgroundForce_hasDerivAt_projected_euler (m : ℕ)
    (H U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hHp : ∀ t p k, H t (p + shift 1 k) = H t p)
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hγp : ∀ t p k, γ t (p + shift 1 k) = γ t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hdecomp : ∀ t, U t = fun p => H t p + PeriodicStationarity.planarGradient (γ t) p)
    (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (U s) (hU s) (hUp s))
      (projection (m : ℝ) (planarSobolev m (backgroundForce H U t)
        (backgroundForce_contDiff H U hH hU t)
        (backgroundForce_periodic H U hH hHp hUp t)) -
        selfConvection m (U t) (hU t) (hUp t)) t :=
  GlobalBackgroundEvolution.backgroundForce_hasDerivAt_projected_euler
    m H U γ hH hU hγ hHp hUp hγp hdiv hdecomp t
    (hasDerivAt_planarSobolev m H hH hHp t)

theorem backgroundForce_projected_euler_equation (m : ℕ)
    (H U : ℝ → Plane → Plane) (γ : ℝ → Plane → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hγ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (γ t))
    (hHp : ∀ t p k, H t (p + shift 1 k) = H t p)
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hγp : ∀ t p k, γ t (p + shift 1 k) = γ t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (hdecomp : ∀ t, U t = fun p => H t p + PeriodicStationarity.planarGradient (γ t) p)
    (t : ℝ) :
    deriv (fun s => planarSobolev m (U s) (hU s) (hUp s)) t +
      selfConvection m (U t) (hU t) (hUp t) =
      projection (m : ℝ) (planarSobolev m (backgroundForce H U t)
        (backgroundForce_contDiff H U hH hU t)
        (backgroundForce_periodic H U hH hHp hUp t)) := by
  rw [(backgroundForce_hasDerivAt_projected_euler m H U γ hH hU hγ hHp hUp hγp
    hdiv hdecomp t).deriv]
  exact sub_add_cancel _ _

end FlowAnalysis.SmoothBackgroundEvolution
