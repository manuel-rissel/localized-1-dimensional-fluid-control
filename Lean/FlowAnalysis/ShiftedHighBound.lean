module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalPulseLimits
public import FlowAnalysis.HigherEnergyForcing

@[expose] public section

/-!
# Uniform higher bounds for the actual shifted free pulse

The shifted remainder is governed by the same actual physical equation as
the proved higher energy estimate, with background sigma times the fixed
shift and with the explicit Sobolev force minus its self-convection minus
sigma times its viscous profile. The latter is uniformly bounded using the
proved physical operator estimates. No stationarity of the fixed shift is
required.
-/

noncomputable section

namespace FlowAnalysis.ShiftedHighBound

open Filter Set
open scoped Topology
open TorusSobolev TorusSmooth SmoothSobolev SobolevLens Periodization
open PhysicalStress CoreTransportSobolev PhysicalQuadratic ViscousProfiles
open MixedLinearity PhysicalScaling ShiftedPhysicalScaling PhysicalPulseBounds
open SobolevScale SobolevProductEstimates HigherEnergyEvolution

abbrev Plane := ℝ × ℝ

/-- The actual constant-in-rescaled-time Sobolev force in the shifted
remainder equation. It includes the fixed shift's genuine self-convection. -/
def shiftedForcing (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (σ ν : ℝ) : Sobolev (n : ℝ) :=
  -selfConvection n ζ hζ hζp - σ • (ν • viscousSobolev n ζ hζ hζp)

theorem norm_shiftedForcing_le (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) {σ ν : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν) :
    ‖shiftedForcing n ζ hζ hζp σ ν‖ ≤
      residualConstant n ν ‖planarSobolev (n + 2) ζ hζ hζp‖ := by
  have hA := norm_viscousSobolev_le n ζ hζ hζp
  have hB := norm_selfConvection_le n ζ hζ hζp
  unfold shiftedForcing
  calc
    _ ≤ ‖-selfConvection n ζ hζ hζp‖ +
        ‖σ • (ν • viscousSobolev n ζ hζ hζp)‖ := norm_sub_le _ _
    _ = ‖selfConvection n ζ hζ hζp‖ + σ * (ν * ‖viscousSobolev n ζ hζ hζp‖) := by
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hσ.1, abs_of_nonneg hν]
    _ ≤ transportConstant n * ‖planarSobolev (n + 2) ζ hζ hζp‖ ^ 2 +
        ν * ((4 * Real.pi ^ 2) * ‖planarSobolev (n + 2) ζ hζ hζp‖) := by
      apply add_le_add hB
      exact (mul_le_of_le_one_left (mul_nonneg hν (norm_nonneg _)) hσ.2).trans
        (mul_le_mul_of_nonneg_left hA hν)
    _ = _ := by unfold residualConstant viscousConstant; ring

theorem scaledShift_divergence (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζd : ∀ p, divergence ζ p = 0) (σ : ℝ) (p : Plane) :
    divergence (fun q => σ • ζ q) p = 0 := by
  rw [PeriodicCoreField.divergence_const_smul hζ, hζd p, mul_zero]

theorem norm_scaledShift_le (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ‖planarSobolev n (fun p => σ • ζ p) (contDiff_const.fun_smul hζ)
      (fun p k => congrArg (fun z : Plane => σ • z) (hζp p k))‖ ≤
      ‖planarSobolev n ζ hζ hζp‖ := by
  rw [planarSobolev_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hσ.2

/-- Exact rearrangement of the already proved shifted remainder equation.
The mixed term is evaluated at the actual background sigma times zeta. -/
theorem shifted_forced_equation (n : ℕ) (ζ w : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ p k, w (p + shift 1 k) = w p)
    (wdot : Sobolev (n : ℝ)) (σ ν : ℝ)
    (heq : wdot + selfConvection n ζ hζ hζp =
      -shiftedResidual n ζ w hζ hw hζp hwp σ ν) :
    wdot + projectedMixed n (fun p => σ • ζ p) w (contDiff_const.fun_smul hζ) hw
      (fun p k => congrArg (fun z : Plane => σ • z) (hζp p k)) hwp +
      σ ^ 2 • (ν • viscousSobolev n w hw hwp) +
      σ ^ 2 • selfConvection n w hw hwp = shiftedForcing n ζ hζ hζp σ ν := by
  have hd : wdot = -shiftedResidual n ζ w hζ hw hζp hwp σ ν -
      selfConvection n ζ hζ hζp := (eq_sub_iff_add_eq).mpr heq
  rw [hd, projectedMixed_smul_left n ζ w hζ hw hζp hwp σ]
  unfold shiftedResidual shiftedForcing
  module

/-- These fixed constants depend only on the shift, viscosity, and initial
size. In particular they do not depend on the unknown remainder or sigma. -/
def shiftedThreshold (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (ν M₀ : ℝ) : ℝ :=
  smallParameterThreshold n ‖planarSobolev (n + 3) ζ hζ hζp‖
    (residualConstant n ν ‖planarSobolev (n + 2) ζ hζ hζp‖) M₀

def shiftedUniformBound (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (ν M₀ : ℝ) : ℝ :=
  uniformHighBound n ‖planarSobolev (n + 3) ζ hζ hζp‖
    (residualConstant n ν ‖planarSobolev (n + 2) ζ hζ hζp‖) M₀

theorem shiftedThreshold_pos (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (ν M₀ : ℝ) :
    0 < shiftedThreshold n ζ hζ hζp ν M₀ := smallParameterThreshold_pos n _ _ _

theorem shiftedThreshold_le_one (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (ν M₀ : ℝ) :
    shiftedThreshold n ζ hζ hζp ν M₀ ≤ 1 :=
  smallParameterThreshold_le_one n (norm_nonneg _) _ _

theorem shiftedUniformBound_nonneg (n : ℕ) (ζ : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p) (ν M₀ : ℝ) :
    0 ≤ shiftedUniformBound n ζ hζ hζp ν M₀ := uniformHighBound_nonneg n _ _ _

/-- The proved higher energy theorem supplies the shifted remainder bound.
Its only trajectory inputs are the actual Hn derivative, actual equation,
and an initial norm bound. No bound on the evolving remainder is assumed. -/
theorem shifted_high_norm_le_of_remainder_equation (n : ℕ) (hn : 4 ≤ n)
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ t p k, w t (p + shift 1 k) = w t p)
    (hζd : ∀ p, divergence ζ p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot : ℝ → Sobolev (n : ℝ)) {σ ν M₀ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : σ ^ 2 ≤ shiftedThreshold n ζ hζ hζp ν M₀)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w r) (hw r) (hwp r)) (wdot t) t)
    (hstart : ‖planarSobolev n (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      wdot t + selfConvection n ζ hζ hζp =
        -shiftedResidual n ζ (w t) hζ (hw t) hζp (hwp t) σ ν) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev n (w t) (hw t) (hwp t)‖ ≤ shiftedUniformBound n ζ hζ hζp ν M₀ := by
  exact HigherEnergyForcing.physical_high_norm_le_of_forced_sobolev_equation n hn
    (fun _ p => σ • ζ p) w (fun _ => contDiff_const.fun_smul hζ) hw
    (fun _ p k => congrArg (fun z : Plane => σ • z) (hζp p k)) hwp
    (fun _ p => scaledShift_divergence ζ hζ hζd σ p) hwd
    wdot (fun _ => shiftedForcing n ζ hζ hζp σ ν)
    (norm_nonneg _) hM₀ (sq_nonneg σ) hν hsmall
    (fun _ _ => norm_scaledShift_le (n + 3) ζ hζ hζp hσ) htime hstart
    (fun t ht => shifted_forced_equation n ζ (w t) hζ (hw t) hζp (hwp t)
      (wdot t) σ ν (heq t ht))
    (fun _ _ => norm_shiftedForcing_le n ζ hζ hζp hσ hν)

/-- The genuine free equation at physical time sigma squared times t
implies the high bound through the proved chain rule and exact rescaling. -/
theorem shifted_high_norm_le_of_free (n : ℕ) (hn : 4 ≤ n)
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ t p k, w t (p + shift 1 k) = w t p)
    (hζd : ∀ p, divergence ζ p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot : ℝ → Sobolev (n : ℝ)) {σ ν M₀ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : σ ^ 2 ≤ shiftedThreshold n ζ hζ hζp ν M₀)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w r) (hw r) (hwp r)) (wdot t) t)
    (hstart : ‖planarSobolev n (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (hfree : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual n (shiftedField ζ w σ (σ ^ 2 * r))
        (shiftedField_contDiff hζ hw σ (σ ^ 2 * r))
        (shiftedField_periodic hζp hwp σ (σ ^ 2 * r))
        (deriv (shiftedSobolev n ζ w hζ hw hζp hwp σ) (σ ^ 2 * r)) 0 ν = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev n (w t) (hw t) (hwp t)‖ ≤ shiftedUniformBound n ζ hζ hζp ν M₀ := by
  apply shifted_high_norm_le_of_remainder_equation n hn ζ w hζ hw hζp hwp hζd hwd
    wdot ⟨hσ.le, hσ₁⟩ hν hM₀ hsmall htime hstart
  intro t ht
  exact remainder_equation_of_free n ζ w hζ hw hζp hwp (wdot t) σ ν t
    (ne_of_gt hσ) (htime t ⟨ht.1, ht.2.le⟩) (hfree t ⟨ht.1, ht.2.le⟩)

/-- Physical-time version: the high bound is independent of delta for
every positive delta below a fixed, explicitly positive threshold. -/
theorem shifted_high_norm_le_sqrt (n : ℕ) (hn : 4 ≤ n)
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ t p k, w t (p + shift 1 k) = w t p)
    (hζd : ∀ p, divergence ζ p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot : ℝ → Sobolev (n : ℝ)) {δ ν M₀ : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : δ ≤ shiftedThreshold n ζ hζ hζp ν M₀)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w r) (hw r) (hwp r)) (wdot t) t)
    (hstart : ‖planarSobolev n (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (hfree : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual n (shiftedField ζ w (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ hw (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp hwp (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev n ζ w hζ hw hζp hwp (Real.sqrt δ)) (δ * r)) 0 ν = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev n (w t) (hw t) (hwp t)‖ ≤ shiftedUniformBound n ζ hζ hζp ν M₀ := by
  apply shifted_high_norm_le_of_free n hn ζ w hζ hw hζp hwp hζd hwd wdot
    (Real.sqrt_pos.mpr hδ)
    ((Real.sqrt_le_one).mpr (hsmall.trans (shiftedThreshold_le_one n ζ hζ hζp ν M₀)))
    hν hM₀ _ htime hstart
  · simpa only [Real.sq_sqrt hδ.le] using hfree
  · simpa only [Real.sq_sqrt hδ.le] using hsmall

/-- The actual quadratic endpoint word has an explicit square-root error
rate, with its higher remainder bound proved from the free equation. -/
theorem quadraticWord_error_le_of_high_equation (m n : ℕ) (hn : 4 ≤ n)
    (hmn : m + 2 ≤ n)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (ζ : Plane → Plane) (w : ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ t p k, w t (p + shift 1 k) = w t p)
    (hζd : ∀ p, divergence ζ p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot_m : ℝ → Sobolev (m : ℝ)) (wdot_n : ℝ → Sobolev (n : ℝ))
    {δ ν M₀ : ℝ} (hδ : 0 < δ) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : δ ≤ shiftedThreshold n ζ hζ hζp ν M₀)
    (htime_m : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot_m t) t)
    (htime_n : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w r) (hw r) (hwp r)) (wdot_n t) t)
    (hstart : ‖planarSobolev n (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (hfree_m : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual m (shiftedField ζ w (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ hw (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp hwp (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hfree_n : ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual n (shiftedField ζ w (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ hw (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp hwp (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev n ζ w hζ hw hζp hwp (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hendpoint : Φ δ (shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ) 0) =
      shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ) δ) :
    ‖QuadraticAvailability.quadraticWord Φ δ (planarSobolev m ζ hζ hζp)
        (planarSobolev m (w 0) (hw 0) (hwp 0)) -
      (planarSobolev m (w 0) (hw 0) (hwp 0) - selfConvection m ζ hζ hζp)‖ ≤
      Real.sqrt δ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖)
        (shiftedUniformBound n ζ hζ hζp ν M₀) := by
  have hh := shifted_high_norm_le_sqrt n hn ζ w hζ hw hζp hwp hζd hwd wdot_n
    hδ hν hM₀ hsmall htime_n hstart hfree_n
  apply PhysicalPulseLimits.quadraticWord_error_le_sqrt m Φ ζ w hζ hw hζp hwp wdot_m
    hδ (hsmall.trans (shiftedThreshold_le_one n ζ hζ hζp ν M₀)) hν
    htime_m hfree_m hendpoint
  intro t ht
  exact (norm_ofSmoothVector_mono hmn (ofPeriodicPlanar (w t) (hw t) (hwp t))).trans
    (hh t ⟨ht.1, ht.2.le⟩)

/-- The physical shifted-word limit with no supplied uniform bound on the
unknown remainder. Genuine free equations and time derivatives are stated
at the desired order and at one higher order n at least max(4,m+2).
The endpoint map must agree with these actual free trajectories. Existence
of such trajectories is an explicit hypothesis. -/
theorem quadraticWord_tendsto_of_free_equations (m n : ℕ) (hn : 4 ≤ n)
    (hmn : m + 2 ≤ n)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (ζ : Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hζp : ∀ p k, ζ (p + shift 1 k) = ζ p)
    (hwp : ∀ δ t p k, w δ t (p + shift 1 k) = w δ t p)
    (hζd : ∀ p, divergence ζ p = 0)
    (hwd : ∀ δ t p, divergence (w δ t) p = 0)
    (wdot_m : ℝ → ℝ → Sobolev (m : ℝ)) (wdot_n : ℝ → ℝ → Sobolev (n : ℝ))
    (x : Sobolev (m : ℝ)) {ν M₀ : ℝ} (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (htime_m : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w δ r) (hw δ r) (hwp δ r)) (wdot_m δ t) t)
    (htime_n : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w δ r) (hw δ r) (hwp δ r)) (wdot_n δ t) t)
    (hstart_m : ∀ δ > 0, planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) = x)
    (hstart_n : ∀ δ > 0, ‖planarSobolev n (w δ 0) (hw δ 0) (hwp δ 0)‖ ≤ M₀)
    (hfree_m : ∀ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual m (shiftedField ζ (w δ) (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ (hw δ) (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp (hwp δ) (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hfree_n : ∀ δ > 0, ∀ r ∈ Icc (0 : ℝ) 1,
      navierStokesResidual n (shiftedField ζ (w δ) (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ (hw δ) (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp (hwp δ) (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev n ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hendpoint : ∀ δ > 0,
      Φ δ (shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ) 0) =
        shiftedSobolev m ζ (w δ) hζ (hw δ) hζp (hwp δ) (Real.sqrt δ) δ) :
    Tendsto (fun δ : ℝ => QuadraticAvailability.quadraticWord Φ δ
      (planarSobolev m ζ hζ hζp) x) (𝓝[>] 0) (𝓝 (x - selfConvection m ζ hζ hζp)) := by
  apply PhysicalPulseLimits.quadraticWord_tendsto_of_uniform_high_bound
    (M := shiftedUniformBound n ζ hζ hζp ν M₀)
    m Φ ζ w hζ hw hζp hwp wdot_m x hν htime_m hfree_m hstart_m hendpoint
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < shiftedThreshold n ζ hζ hζp ν M₀ :=
    (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).eventually
      (Iio_mem_nhds (shiftedThreshold_pos n ζ hζ hζp ν M₀))
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hs
  have hh := shifted_high_norm_le_sqrt n hn ζ (w δ) hζ (hw δ) hζp (hwp δ)
    hζd (hwd δ) (wdot_n δ) hδ hν hM₀ hs.le (htime_n δ hδ) (hstart_n δ hδ) (hfree_n δ hδ)
  intro t ht
  exact (norm_ofSmoothVector_mono hmn
    (ofPeriodicPlanar (w δ t) (hw δ t) (hwp δ t))).trans (hh t ⟨ht.1, ht.2.le⟩)

end FlowAnalysis.ShiftedHighBound
