module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalPulseBounds
public import FlowAnalysis.PhysicalAvailability

@[expose] public section

/-!
# Shifted physical endpoint limits from actual solution data

The norm estimates used here have already been proved for the actual
Navier--Stokes spatial operators. A family supplies its actual free equation,
true temporal derivatives, initial condition, and compatibility with the
free endpoint map. The parameter-independent higher Sobolev bound is a
separate, explicit analytic hypothesis. No existence theorem is asserted.

The resulting limit uses the original physical time parameter delta and
the actual quadratic word, and so fits the physical availability theorem
without any globally defined same-order bilinear convection map.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPulseLimits

open Filter Set
open scoped Topology
open TorusSobolev Periodization CoreTransportSobolev PhysicalQuadratic PhysicalScaling
open QuadraticAvailability ShiftedPhysicalScaling PhysicalPulseBounds PhysicalAvailability

abbrev Plane := ℝ × ℝ

/-- The actual shifted endpoint error, with all spatial estimates discharged. -/
theorem quadraticWord_error_le_sqrt (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : ℝ → Sobolev (m : ℝ)) {δ ν M : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 ≤ ν)
    (hwd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) (wdot r) r)
    (hfree : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual m (shiftedField ζ w (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ hw (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp hwp (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hendpoint : Φ δ (shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ) 0) =
      shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ) δ)
    (hhigh : ∀ r ∈ Ico (0 : ℝ) 1, ‖planarSobolev (m + 2) (w r) (hw r) (hwp r)‖ ≤ M) :
    ‖quadraticWord Φ δ (planarSobolev m ζ hζ hζp) (planarSobolev m (w 0) (hw 0) (hwp 0)) -
      (planarSobolev m (w 0) (hw 0) (hwp 0) - selfConvection m ζ hζ hζp)‖ ≤
      Real.sqrt δ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M := by
  have hend := quadraticWord_eq_remainder m Φ ζ w hζ hw hζp hwp
    (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
    (by simpa only [Real.sq_sqrt hδ.le] using hendpoint)
  rw [Real.sq_sqrt hδ.le] at hend
  rw [hend]
  exact physical_endpoint_error_le_sqrt m ζ w hζ hw hζp hwp wdot hδ hδ₁ hν hwd hfree hhigh

/-- Genuine shifted free limit from actual smooth free-solution data and a
uniform high-order remainder bound. The latter is an explicit construction-
specific obligation, not included in any well-posedness assertion. -/
theorem quadraticWord_tendsto_of_uniform_high_bound (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (ζ : Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ δ t p n, w δ t (p + shift 1 n) = w δ t p)
    (wdot : ℝ → ℝ → Sobolev (m : ℝ)) (x : Sobolev (m : ℝ)) {ν M : ℝ}
    (hν : 0 ≤ ν)
    (hwd : ∀ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => planarSobolev m (w δ t) (hw δ t) (hwp δ t)) (wdot δ r) r)
    (hfree : ∀ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual m (shiftedField ζ (w δ) (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ (hw δ) (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp (hwp δ) (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hstart : ∀ δ > 0, planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) = x)
    (hendpoint : ∀ δ > 0,
      Φ δ (shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ) 0) =
        shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ) δ)
    (hhigh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ r ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (m + 2) (w δ r) (hw δ r) (hwp δ r)‖ ≤ M) :
    Tendsto (fun δ : ℝ => quadraticWord Φ δ (planarSobolev m ζ hζ hζp) x)
      (𝓝[>] 0) (𝓝 (x - selfConvection m ζ hζ hζp)) := by
  let K : ℝ := shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt₀ : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    simpa only [Real.sqrt_zero] using
      hsqrt₀.tendsto.mono_left nhdsWithin_le_nhds
  have hrate : Tendsto (fun δ : ℝ => Real.sqrt δ * K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hsqrt.mul_const K
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hεrate := hrate.eventually (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hsmall, hhigh, hεrate] with δ hδ hδ₁ hh hr
  have hb := quadraticWord_error_le_sqrt m Φ ζ (w δ) hζ (hw δ) hζp (hwp δ)
    (wdot δ) hδ hδ₁ hν (hwd δ hδ) (hfree δ hδ) (hendpoint δ hδ) hh
  rw [hstart δ hδ] at hb
  rw [dist_eq_norm]
  exact hb.trans_lt hr

end FlowAnalysis.PhysicalPulseLimits
