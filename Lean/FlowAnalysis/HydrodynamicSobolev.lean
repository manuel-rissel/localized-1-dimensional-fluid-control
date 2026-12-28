module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.HydrodynamicError
public import FlowAnalysis.SobolevInterpolation

@[expose] public section

/-!
# Actual Sobolev hydrodynamic limit from a uniform higher norm

The proved physical L2 error estimate is combined with genuine Fourier
interpolation. For m>=2, a uniform H^{2m} bound controls both the H^{m+2}
residual norm and the high-order interpolation factor. This proves uniform
H^m convergence with an explicit square-root rate. The stronger O(delta)
rate in H^m is not claimed by this interpolation argument.

Actual solution equations, temporal regularity, and uniform H^{2m} bounds
are visible hypotheses. The operator and error-energy estimates are proved
internally by the imported physical analytic modules.
-/

noncomputable section

namespace FlowAnalysis.HydrodynamicSobolev

open Filter Set
open scoped Topology
open TorusSobolev CoreTransportSobolev Periodization PhysicalStress PhysicalScaling
open PhysicalEnergy PhysicalPulseBounds HydrodynamicError SobolevInterpolation SobolevScale

abbrev Plane := ℝ × ℝ

def interpolationConstant (m : ℕ) (ν D M V : ℝ) : ℝ :=
  Real.sqrt (ScaledEstimates.errorConstant (4 * D + 1) ((residualConstant m ν M) ^ 2) * (M + V))

theorem interpolationConstant_nonneg (m : ℕ) (ν D M V : ℝ) :
    0 ≤ interpolationConstant m ν D M V := Real.sqrt_nonneg _

theorem interpolationConstant_sq (m : ℕ) {ν D M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) :
    interpolationConstant m ν D M V ^ 2 =
      ScaledEstimates.errorConstant (4 * D + 1) ((residualConstant m ν M) ^ 2) * (M + V) :=
  Real.sq_sqrt (mul_nonneg (ScaledEstimates.errorConstant_nonneg _ _) (add_nonneg hM hV))

/-- Uniform Hm error from actual equations and uniform H^{2m} bounds. -/
theorem hydrodynamic_sobolev_error_le (m : ℕ) (hm : 2 ≤ m) (U w v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (hvd : ∀ t p, divergence (v t) p = 0)
    (wdot vdot g : ℝ → Sobolev (m : ℝ)) {D M V δ ν : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hV : 0 ≤ V) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : planarSobolev m (w 0) (hw 0) (hwp 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t) (wdot t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh_w : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (w t) (hw t) (hwp t)‖ ≤ M)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t)‖ ≤
        Real.sqrt δ * interpolationConstant m ν D M V := by
  have hlow := hydrodynamic_L2_error_le m U w v hU hw hv hUp hwp hvp hUd hwd hvd
    wdot vdot g hD hM hδ hν hbackground hwt hvt hstart hnonlinear hlinear
    (fun t ht => (norm_ofSmoothVector_mono (by omega : m + 2 ≤ 2 * m)
      (SobolevLens.ofPeriodicPlanar (w t) (hw t) (hwp t))).trans
      (hhigh_w t ⟨ht.1, ht.2.le⟩))
  intro t ht
  have hh : ‖planarSobolev (2 * m) (w t) (hw t) (hwp t) -
      planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ M + V :=
    (norm_sub_le _ _).trans (add_le_add (hhigh_w t ht) (hhigh_v t ht))
  have hb := norm_smooth_sub_le_of_bounds m
    (SobolevLens.ofPeriodicPlanar (w t) (hw t) (hwp t))
    (SobolevLens.ofPeriodicPlanar (v t) (hv t) (hvp t)) (hlow t ht) hh
  have hfactor : 0 ≤ ScaledEstimates.errorConstant (4 * D + 1)
      ((residualConstant m ν M) ^ 2) * (M + V) :=
    mul_nonneg (ScaledEstimates.errorConstant_nonneg _ _) (add_nonneg hM hV)
  simpa only [planarSobolev, mul_assoc, Real.sqrt_mul' δ hfactor,
    interpolationConstant] using hb

/-- Actual uniform Hm convergence of the hydrodynamic remainder, conditional
only on the stated solution data and a parameter-independent high bound. -/
theorem hydrodynamic_uniform_convergence (m : ℕ) (hm : 2 ≤ m)
    (U v : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ δ t p n, w δ t (p + shift 1 n) = w δ t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ δ t p, divergence (w δ t) p = 0)
    (hvd : ∀ t p, divergence (v t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (m : ℝ)) (vdot g : ℝ → Sobolev (m : ℝ))
    {D M V ν : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hV : 0 ≤ V) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : ∀ δ > 0,
      planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t)
        (wdot δ t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh_w : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev (2 * m) (w δ t) (hw δ t) (hwp δ t)‖ ≤ M)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    TendstoUniformlyOn (fun δ t => planarSobolev m (w δ t) (hw δ t) (hwp δ t))
      (fun t => planarSobolev m (v t) (hv t) (hvp t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt₀ : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    simpa only [Real.sqrt_zero] using hsqrt₀.tendsto.mono_left nhdsWithin_le_nhds
  apply ScaledEstimates.tendstoUniformlyOn_of_norm_error_bound hsqrt
  filter_upwards [self_mem_nhdsWithin, hhigh_w] with δ hδ hh
  exact hydrodynamic_sobolev_error_le m hm U (w δ) v hU (hw δ) hv hUp (hwp δ) hvp
    hUd (hwd δ) hvd (wdot δ) vdot g hD hM hV hδ.le hν hbackground
    (hwt δ hδ) hvt (hstart δ hδ) (hnonlinear δ hδ) hlinear hh hhigh_v

end FlowAnalysis.HydrodynamicSobolev
