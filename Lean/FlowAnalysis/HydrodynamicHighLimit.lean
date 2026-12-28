module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.HydrodynamicSobolev
public import FlowAnalysis.HigherEnergyForcing

@[expose] public section

/-!
# Hydrodynamic convergence with the unknown high bound proved

The actual higher energy estimate gives a parameter-independent H^{2m}
bound for the nonlinear perturbation family from its initial norm, the
prescribed smooth background, the force, and the actual evolution
equation. Combining that result with the actual L² error estimate and
Fourier interpolation proves uniform H^m convergence for m >= 2.

No high-norm bound or energy inequality for the unknown family is an
assumption. Bounds on the prescribed linearized reference and background
remain inputs. At this interface the actual equations and time
regularity at the two Sobolev orders are stated separately. Existence
and the stated space-time regularity of those solutions remain inputs.
-/

noncomputable section

namespace FlowAnalysis.HydrodynamicHighLimit

open Filter Set
open scoped Topology
open TorusSobolev CoreTransportSobolev Periodization PhysicalStress PhysicalScaling
open PhysicalQuadratic ViscousProfiles PhysicalEnergy HydrodynamicSobolev
open HigherEnergyEvolution HigherEnergyForcing

abbrev Plane := ℝ × ℝ

/-- The unknown high bound follows uniformly for sufficiently small
positive parameters from the original high-order equation. The force
is an element of the genuine Sobolev space and need not be assigned a
smooth physical representative. -/
theorem eventually_high_bound_of_forced_equations (n : ℕ) (hn : 4 ≤ n)
    (U : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hwp : ∀ δ t p k, w δ t (p + shift 1 k) = w δ t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ δ t p, divergence (w δ t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (n : ℝ)) (f : ℝ → Sobolev (n : ℝ))
    {D F M₀ ν : ℝ} (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (n + 3) (U t) (hU t) (hUp t)‖ ≤ D)
    (htime : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hstart : ∀ δ > 0, ‖planarSobolev n (w δ 0) (hw δ 0) (hwp δ 0)‖ ≤ M₀)
    (heq : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      wdot δ t + projectedMixed n (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t) +
        δ • (ν • viscousSobolev n (w δ t) (hw δ t) (hwp δ t)) +
        δ • selfConvection n (w δ t) (hw δ t) (hwp δ t) = f t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖f t‖ ≤ F) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev n (w δ t) (hw δ t) (hwp δ t)‖ ≤ uniformHighBound n D F M₀ := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ smallParameterThreshold n D F M₀ :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).eventually
      (Iio_mem_nhds (smallParameterThreshold_pos n D F M₀))).mono (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
  exact physical_high_norm_le_of_forced_sobolev_equation n hn U (w δ) hU (hw δ)
    hUp (hwp δ) hUd (hwd δ) (wdot δ) f hD hM₀ hδ.le hν hδsmall hbackground
    (htime δ hδ) (hstart δ hδ) (heq δ hδ) hforcing

/-- Genuine uniform H^m hydrodynamic convergence, with the nonlinear
family's required H^{2m} bound proved from its equation and bounded data.
The prescribed reference's high norm remains a data bound. -/
theorem hydrodynamic_uniform_convergence_of_equations (m : ℕ) (hm : 2 ≤ m)
    (U v : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hwp : ∀ δ t p k, w δ t (p + shift 1 k) = w δ t p)
    (hvp : ∀ t p k, v t (p + shift 1 k) = v t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ δ t p, divergence (w δ t) p = 0)
    (hvd : ∀ t p, divergence (v t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (m : ℝ)) (vdot g : ℝ → Sobolev (m : ℝ))
    (wdotHigh : ℝ → ℝ → Sobolev ((2 * m : ℕ) : ℝ))
    (gHigh : ℝ → Sobolev ((2 * m : ℕ) : ℝ))
    {D DHigh F M₀ V ν : ℝ}
    (hD : 0 ≤ D) (hDHigh : 0 ≤ DHigh) (hM₀ : 0 ≤ M₀) (hV : 0 ≤ V) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hbackgroundHigh : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (2 * m + 3) (U t) (hU t) (hUp t)‖ ≤ DHigh)
    (hwt : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hwtHigh : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev (2 * m) (w δ r) (hw δ r) (hwp δ r))
        (wdotHigh δ t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : ∀ δ > 0,
      planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) =
        planarSobolev m (v 0) (hv 0) (hvp 0))
    (hstartHigh : ∀ δ > 0,
      ‖planarSobolev (2 * m) (w δ 0) (hw δ 0) (hwp δ 0)‖ ≤ M₀)
    (hnonlinear : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t)
        (wdot δ t) (g t) δ ν = 0)
    (hnonlinearHigh : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      wdotHigh δ t +
        projectedMixed (2 * m) (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t) +
        δ • (ν • viscousSobolev (2 * m) (w δ t) (hw δ t) (hwp δ t)) +
        δ • selfConvection (2 * m) (w δ t) (hw δ t) (hwp δ t) = gHigh t)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hforcingHigh : ∀ t ∈ Ico (0 : ℝ) 1, ‖gHigh t‖ ≤ F)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    TendstoUniformlyOn (fun δ t => planarSobolev m (w δ t) (hw δ t) (hwp δ t))
      (fun t => planarSobolev m (v t) (hv t) (hvp t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  have hhigh_w := eventually_high_bound_of_forced_equations (2 * m) (by omega)
    U w hU hw hUp hwp hUd hwd wdotHigh gHigh hDHigh hM₀ hν hbackgroundHigh
    hwtHigh hstartHigh hnonlinearHigh hforcingHigh
  exact HydrodynamicSobolev.hydrodynamic_uniform_convergence m hm U v w hU hw hv
    hUp hwp hvp hUd hwd hvd wdot vdot g hD
    (uniformHighBound_nonneg (2 * m) DHigh F M₀) hV hν hbackground hwt hvt
    hstart hnonlinear hlinear hhigh_w hhigh_v

end FlowAnalysis.HydrodynamicHighLimit
