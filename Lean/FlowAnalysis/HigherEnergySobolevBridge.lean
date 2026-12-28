module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.BoundedDerivative
public import FlowAnalysis.HigherEnergyEvolution

@[expose] public section

/-!
# From one genuine Sobolev equation to the higher energy estimate

The spatial derivatives in the higher energy argument are bounded maps
from H^m to L², rather than bounded derivatives on H^m. Applying these
maps to the actual H^m evolution equation produces every differentiated
physical equation used by the energy proof. Their continuity also turns
a single genuine H^m time derivative into all the required L² time
derivatives. Consequently, the final uniform estimate below assumes the
original physical equation and its stated Sobolev time regularity, with
no supplied differentiated equation or high energy inequality.

Existence and the specified smoothness and time regularity of the
trajectory remain explicit assumptions.
-/

noncomputable section

namespace FlowAnalysis.HigherEnergySobolevBridge

open Set TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PeriodicSobolev Periodization PhysicalStress CoreTransportSobolev
open PhysicalQuadratic ViscousProfiles BoundedDerivative HigherEnergyEvolution

abbrev Plane := ℝ × ℝ

theorem multiDerivative_projectedMixed (m : ℕ) (a : MultiIndex m)
    (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    multiDerivative m a (projectedMixed m U w hU hw hUp hwp) =
      differentiatedMixed m U w hU hw hUp hwp a := by
  unfold projectedMixed differentiatedMixed
  rw [multiDerivative_projection, multiDerivative_planarSobolev]

theorem multiDerivative_selfConvection (m : ℕ) (a : MultiIndex m)
    (w : Plane → Plane) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    multiDerivative m a (selfConvection m w hw hwp) =
      differentiatedSelf m w hw hwp a := by
  unfold selfConvection projectedTransport differentiatedSelf
  rw [multiDerivative_projection, multiDerivative_planarSobolev]

theorem multiDerivative_viscousSobolev (m : ℕ) (a : MultiIndex m)
    (w : Plane → Plane) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    multiDerivative m a (viscousSobolev m w hw hwp) =
      differentiatedViscous m w hw hwp a := by
  unfold viscousSobolev differentiatedViscous
  rw [multiDerivative_planarSobolev]

/-- The actual rescaled perturbation equation in the genuine H^m space.
All nonlinear and viscous terms are formed from the given smooth
physical fields, then realized in that Sobolev space. -/
def SobolevEquation (m : ℕ) (U w g : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (wdot : Sobolev (m : ℝ)) (δ ν : ℝ) : Prop :=
  wdot + projectedMixed m U w hU hw hUp hwp +
    δ • (ν • viscousSobolev m w hw hwp) +
    δ • selfConvection m w hw hwp = planarSobolev m g hg hgp

/-- Bounded spatial differentiation of the genuine Sobolev equation
gives the exact physical equations used in the finite derivative energy. -/
theorem differentiatedEquation_of_sobolevEquation (m : ℕ) (U w g : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (wdot : Sobolev (m : ℝ)) (δ ν : ℝ)
    (heq : SobolevEquation m U w g hU hw hg hUp hwp hgp wdot δ ν) :
    DifferentiatedEquation m U w g hU hw hg hUp hwp hgp
      (fun a => multiDerivative m a wdot) δ ν := by
  intro a
  unfold SobolevEquation at heq
  have hmap := congrArg ((multiDerivative m a).restrictScalars ℝ) heq
  simp only [map_add, map_smul] at hmap
  change multiDerivative m a wdot +
    multiDerivative m a (projectedMixed m U w hU hw hUp hwp) +
    δ • (ν • multiDerivative m a (viscousSobolev m w hw hwp)) +
    δ • multiDerivative m a (selfConvection m w hw hwp) =
    multiDerivative m a (planarSobolev m g hg hgp) at hmap
  simpa only [multiDerivative_projectedMixed, multiDerivative_viscousSobolev,
    multiDerivative_selfConvection, multiDerivative_planarSobolev] using hmap

/-- A uniform higher Sobolev bound derived from one actual H^m equation
and one actual H^m-valued time derivative. The high bound and admissible
small parameter are explicit and independent of the viscosity. -/
theorem physical_high_norm_le_of_sobolev_equation (m : ℕ) (hm : 4 ≤ m)
    (U w g : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hg : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (g t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hgp : ∀ t p n, g t (p + shift 1 n) = g t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot : ℝ → Sobolev (m : ℝ)) {D F M₀ δ ν : ℝ}
    (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hsmall : δ ≤ smallParameterThreshold m D F M₀)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (m + 3) (U t) (hU t) (hUp t)‖ ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hstart : ‖planarSobolev m (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      SobolevEquation m (U t) (w t) (g t) (hU t) (hw t) (hg t)
        (hUp t) (hwp t) (hgp t) (wdot t) δ ν)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev m (g t) (hg t) (hgp t)‖ ≤ F) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev m (w t) (hw t) (hwp t)‖ ≤ uniformHighBound m D F M₀ := by
  apply physical_high_norm_le_of_equation m hm U w g hU hw hg hUp hwp hgp hUd hwd
    (fun t a => multiDerivative m a (wdot t)) hD hM₀ hδ hν hsmall hbackground
    _ hstart _ hforcing
  · intro t ht a
    exact hasDerivAt_derivativeField_of_planarSobolev m a w hw hwp (htime t ht)
  · intro t ht
    exact differentiatedEquation_of_sobolevEquation m (U t) (w t) (g t)
      (hU t) (hw t) (hg t) (hUp t) (hwp t) (hgp t) (wdot t) δ ν (heq t ht)

end FlowAnalysis.HigherEnergySobolevBridge
