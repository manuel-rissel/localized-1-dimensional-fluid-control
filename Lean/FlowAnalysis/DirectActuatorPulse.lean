module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.HigherEnergyForcing
public import FlowAnalysis.PhysicalPulseBounds

@[expose] public section

/-!
# Direct constant-force pulses from actual physical trajectories

A supplied smooth physical trajectory satisfies the actual projected
Navier--Stokes equation with physical force `delta⁻¹` times a fixed smooth
profile, only on the physical interval `[0,delta]`. Time rescaling produces
the genuine small-parameter equation. The actual higher energy estimate
then proves its high bound, and the physical residual estimate gives an
explicit order-delta endpoint error. No bound on the evolving trajectory
or endpoint limit is an input. Existence and the stated time regularity of
the physical trajectory remain the standard solution-theory input.

The curve is defined on the real line to express genuine two-sided endpoint
derivatives; its equation is imposed only on the displayed forward interval.
There is no assertion of backward Navier--Stokes evolution.
-/

noncomputable section

namespace FlowAnalysis.DirectActuatorPulse

open Set Filter
open scoped Topology
open RealSmoothSobolev TorusSobolev CoreTransportSobolev
open PhysicalStress PhysicalQuadratic ViscousProfiles MixedLinearity
open HigherEnergyEvolution HigherEnergyForcing PhysicalPulseBounds SobolevScale

abbrev Plane := ℝ × ℝ

/-- The genuine Leray projection of the original physical actuator. -/
def projected (m : ℕ) (f : SmoothField) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (realize m f)

theorem projected_smul (m : ℕ) (f : SmoothField) (a : ℝ) :
    projected m (a • f) = a • projected m f := by
  unfold projected
  rw [map_smul]
  exact ((projection (m : ℝ)).restrictScalars ℝ).map_smul a (realize m f)

/-- The rescaled trajectory is an actual physical field, with no amplitude
change or subtraction. -/
def rescaled (u : ℝ → SmoothField) (δ r : ℝ) : SmoothField := u (δ * r)

theorem physical_time_mem {δ r : ℝ} (hδ : 0 ≤ δ) (hr : r ∈ Icc (0 : ℝ) 1) :
    δ * r ∈ Icc (0 : ℝ) δ :=
  ⟨mul_nonneg hδ hr.1, by simpa using mul_le_mul_of_nonneg_left hr.2 hδ⟩

theorem rescaled_hasDerivAt (m : ℕ) (u : ℝ → SmoothField)
    (udot : ℝ → Sobolev (m : ℝ)) (δ r : ℝ)
    (htime : HasDerivAt (fun t => realize m (u t)) (udot (δ * r)) (δ * r)) :
    HasDerivAt (fun t => realize m (rescaled u δ t)) (δ • udot (δ * r)) r := by
  have h := htime.scomp r ((hasDerivAt_id r).const_mul δ)
  simpa only [rescaled, Function.comp_def, mul_one] using h

/-- Multiplying the actual forced physical equation by the time scale
gives the genuine rescaled Navier--Stokes equation. -/
theorem rescaled_equation (m : ℕ) (u : ℝ → SmoothField)
    (udot : ℝ → Sobolev (m : ℝ)) (f : SmoothField) {δ : ℝ}
    (hδ : δ ≠ 0) (ν r : ℝ)
    (heq : udot (δ * r) + ν • viscousSobolev m (u (δ * r))
        (smooth _) (periodic _) + selfConvection m (u (δ * r)) (smooth _) (periodic _) =
      δ⁻¹ • projected m f) :
    δ • udot (δ * r) + δ • (ν • viscousSobolev m (rescaled u δ r)
        (smooth _) (periodic _)) +
      δ • selfConvection m (rescaled u δ r) (smooth _) (periodic _) = projected m f := by
  have h := congrArg (fun q : Sobolev (m : ℝ) => δ • q) heq
  simpa only [rescaled, smul_add, smul_smul, mul_inv_cancel₀ hδ, one_smul] using h

theorem mixed_zero_left (m : ℕ) (w : SmoothField) :
    projectedMixed m (fun _ : Plane => 0) w contDiff_const (smooth w)
      (fun _ _ => rfl) (periodic w) = 0 := by
  simpa only [zero_smul] using
    projectedMixed_smul_left m w w (smooth w) (smooth w) (periodic w) (periodic w) 0

/-- Explicit data-dependent threshold, independent of the unknown path. -/
def threshold (n : ℕ) (f : SmoothField) (M₀ : ℝ) : ℝ :=
  smallParameterThreshold n 0 ‖projected n f‖ M₀

def highBound (n : ℕ) (f : SmoothField) (M₀ : ℝ) : ℝ :=
  uniformHighBound n 0 ‖projected n f‖ M₀

theorem threshold_pos (n : ℕ) (f : SmoothField) (M₀ : ℝ) : 0 < threshold n f M₀ :=
  smallParameterThreshold_pos n 0 _ M₀

theorem highBound_nonneg (n : ℕ) (f : SmoothField) (M₀ : ℝ) : 0 ≤ highBound n f M₀ :=
  uniformHighBound_nonneg n 0 _ M₀

/-- The actual high-order forced equation supplies the needed uniform bound.
The hypotheses concern the initial norm, not the evolving trajectory. -/
theorem high_norm_le (n : ℕ) (hn : 4 ≤ n) (u : ℝ → SmoothField)
    (udot : ℝ → Sobolev (n : ℝ)) (f : SmoothField) {δ ν M₀ : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : δ ≤ threshold n f M₀)
    (hdiv : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (htime : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt (fun s => realize n (u s)) (udot t) t)
    (hstart : ‖realize n (u 0)‖ ≤ M₀)
    (heq : ∀ t ∈ Icc (0 : ℝ) δ,
      udot t + ν • viscousSobolev n (u t) (smooth _) (periodic _) +
        selfConvection n (u t) (smooth _) (periodic _) = δ⁻¹ • projected n f) :
    ∀ r ∈ Icc (0 : ℝ) 1, ‖realize n (rescaled u δ r)‖ ≤ highBound n f M₀ := by
  apply physical_high_norm_le_of_forced_sobolev_equation n hn
    (fun _ _ => 0) (fun r => (rescaled u δ r : Plane → Plane))
    (fun _ => contDiff_const) (fun r => smooth (rescaled u δ r))
    (fun _ _ _ => rfl) (fun r => periodic (rescaled u δ r))
    (fun _ _ => by simp [divergence, PhysicalStress.directional])
    (fun r p => hdiv (δ * r) p)
    (fun r => δ • udot (δ * r)) (fun _ => projected n f)
    (D := 0) (F := ‖projected n f‖) (M₀ := M₀) (δ := δ) (ν := ν)
    (by norm_num) hM₀ hδ.le hν hsmall
  · intro r _
    change ‖realize (n + 3) (0 : SmoothField)‖ ≤ 0
    simp only [map_zero, norm_zero, le_refl]
  · intro r hr
    exact rescaled_hasDerivAt n u udot δ r (htime (δ * r) (physical_time_mem hδ.le hr))
  · change ‖realize n (rescaled u δ 0)‖ ≤ M₀
    simpa only [rescaled, mul_zero] using hstart
  · intro r hr
    rw [mixed_zero_left n (rescaled u δ r), add_zero]
    exact rescaled_equation n u udot f (ne_of_gt hδ) ν r
      (heq (δ * r) (physical_time_mem hδ.le ⟨hr.1, hr.2.le⟩))
  · intro _ _
    exact le_rfl

/-- The entire rescaled physical trajectory has an order-delta affine
comparison bound, with its required high norm proved from the equation. -/
theorem trajectory_error_le (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (u : ℝ → SmoothField) (udot_m : ℝ → Sobolev (m : ℝ))
    (udot_n : ℝ → Sobolev (n : ℝ)) (f : SmoothField) {δ ν M₀ : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : δ ≤ threshold n f M₀)
    (hdiv : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (htime_m : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize m (u s)) (udot_m t) t)
    (htime_n : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize n (u s)) (udot_n t) t)
    (hstart : ‖realize n (u 0)‖ ≤ M₀)
    (heq_m : ∀ t ∈ Icc (0 : ℝ) δ,
      udot_m t + ν • viscousSobolev m (u t) (smooth _) (periodic _) +
        selfConvection m (u t) (smooth _) (periodic _) = δ⁻¹ • projected m f)
    (heq_n : ∀ t ∈ Icc (0 : ℝ) δ,
      udot_n t + ν • viscousSobolev n (u t) (smooth _) (periodic _) +
        selfConvection n (u t) (smooth _) (periodic _) = δ⁻¹ • projected n f) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      ‖realize m (rescaled u δ r) - (realize m (u 0) + r • projected m f)‖ ≤
        (δ * residualConstant m ν (highBound n f M₀)) * r := by
  have hhigh := high_norm_le n hn u udot_n f hδ hν hM₀ hsmall hdiv htime_n hstart heq_n
  let w : ℝ → Sobolev (m : ℝ) := fun r => realize m (rescaled u δ r)
  let wd : ℝ → Sobolev (m : ℝ) := fun r => δ • udot_m (δ * r)
  let R : ℝ → Sobolev (m : ℝ) := fun r =>
    smallResidual m (rescaled u δ r) (smooth _) (periodic _) δ ν
  have hwd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt w (wd r) r := by
    intro r hr
    exact rescaled_hasDerivAt m u udot_m δ r (htime_m (δ * r) (physical_time_mem hδ.le hr))
  have heq : ∀ r ∈ Icc (0 : ℝ) 1, wd r + (-projected m f) = -R r := by
    intro r hr
    have h := rescaled_equation m u udot_m f (ne_of_gt hδ) ν r
      (heq_m (δ * r) (physical_time_mem hδ.le hr))
    rw [← h]
    dsimp [wd, R]
    unfold smallResidual
    rw [smul_add]
    module
  have hbound : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖R r‖ ≤ δ * residualConstant m ν (highBound n f M₀) := by
    intro r hr
    apply norm_smallResidual_le m (rescaled u δ r) (smooth _) (periodic _) hδ.le hν
    apply (norm_ofSmoothVector_mono hmn
      (SobolevLens.ofPeriodicPlanar (rescaled u δ r) (smooth _) (periodic _))).trans
    exact hhigh r ⟨hr.1, hr.2.le⟩
  intro r hr
  have h := ShiftedPhysicalScaling.norm_error_le_of_residual hwd heq hbound r hr
  simpa only [w, rescaled, mul_zero, smul_neg, sub_neg_eq_add] using h

/-- The actual physical endpoint approaches the translated initial state
at an explicit order-delta rate. -/
theorem endpoint_error_le (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (u : ℝ → SmoothField) (udot_m : ℝ → Sobolev (m : ℝ))
    (udot_n : ℝ → Sobolev (n : ℝ)) (f : SmoothField) {δ ν M₀ : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀)
    (hsmall : δ ≤ threshold n f M₀)
    (hdiv : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (htime_m : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize m (u s)) (udot_m t) t)
    (htime_n : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize n (u s)) (udot_n t) t)
    (hstart : ‖realize n (u 0)‖ ≤ M₀)
    (heq_m : ∀ t ∈ Icc (0 : ℝ) δ,
      udot_m t + ν • viscousSobolev m (u t) (smooth _) (periodic _) +
        selfConvection m (u t) (smooth _) (periodic _) = δ⁻¹ • projected m f)
    (heq_n : ∀ t ∈ Icc (0 : ℝ) δ,
      udot_n t + ν • viscousSobolev n (u t) (smooth _) (periodic _) +
        selfConvection n (u t) (smooth _) (periodic _) = δ⁻¹ • projected n f) :
    ‖realize m (u δ) - (realize m (u 0) + projected m f)‖ ≤
      δ * residualConstant m ν (highBound n f M₀) := by
  simpa only [rescaled, mul_one, one_smul] using
    trajectory_error_le m n hn hmn u udot_m udot_n f hδ hν hM₀ hsmall hdiv
      htime_m htime_n hstart heq_m heq_n 1 (by constructor <;> norm_num)

/-- Uniform affine-limit convergence for actual constant-force pulse
families. No evolving high bound or singular limit is supplied. -/
theorem trajectory_tendstoUniformlyOn (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (u : ℝ → ℝ → SmoothField) (udot_m : ℝ → ℝ → Sobolev (m : ℝ))
    (udot_n : ℝ → ℝ → Sobolev (n : ℝ)) (f v : SmoothField) {ν : ℝ}
    (hν : 0 ≤ ν)
    (hdiv : ∀ δ t p, divergence (u δ t : Plane → Plane) p = 0)
    (htime_m : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize m (u δ s)) (udot_m δ t) t)
    (htime_n : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize n (u δ s)) (udot_n δ t) t)
    (hstart : ∀ δ > 0, u δ 0 = v)
    (heq_m : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      udot_m δ t + ν • viscousSobolev m (u δ t) (smooth _) (periodic _) +
        selfConvection m (u δ t) (smooth _) (periodic _) = δ⁻¹ • projected m f)
    (heq_n : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      udot_n δ t + ν • viscousSobolev n (u δ t) (smooth _) (periodic _) +
        selfConvection n (u δ t) (smooth _) (periodic _) = δ⁻¹ • projected n f) :
    TendstoUniformlyOn (fun δ r => realize m (u δ (δ * r)))
      (fun r => realize m v + r • projected m f) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  let M₀ := ‖realize n v‖
  let K := residualConstant m ν (highBound n f M₀)
  have hK : 0 ≤ K := residualConstant_nonneg m hν (highBound_nonneg n f M₀)
  have hδlim : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ScaledEstimates.tendstoUniformlyOn_of_norm_error_bound (K := K) hδlim
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ threshold n f M₀ :=
    (hδlim.eventually (Iio_mem_nhds (threshold_pos n f M₀))).mono (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
  intro r hr
  have hs : ‖realize n (u δ 0)‖ ≤ M₀ := by rw [hstart δ hδ]
  have h := trajectory_error_le m n hn hmn (u δ) (udot_m δ) (udot_n δ) f
    hδ hν (norm_nonneg _) hδsmall (hdiv δ) (htime_m δ hδ) (htime_n δ hδ)
    hs (heq_m δ hδ) (heq_n δ hδ) r hr
  rw [hstart δ hδ] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hδ.le hK) hr.2)

/-- Direct actuator endpoint limit in the actual Sobolev topology. -/
theorem endpoint_tendsto (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (u : ℝ → ℝ → SmoothField) (udot_m : ℝ → ℝ → Sobolev (m : ℝ))
    (udot_n : ℝ → ℝ → Sobolev (n : ℝ)) (f v : SmoothField) {ν : ℝ}
    (hν : 0 ≤ ν)
    (hdiv : ∀ δ t p, divergence (u δ t : Plane → Plane) p = 0)
    (htime_m : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize m (u δ s)) (udot_m δ t) t)
    (htime_n : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s => realize n (u δ s)) (udot_n δ t) t)
    (hstart : ∀ δ > 0, u δ 0 = v)
    (heq_m : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      udot_m δ t + ν • viscousSobolev m (u δ t) (smooth _) (periodic _) +
        selfConvection m (u δ t) (smooth _) (periodic _) = δ⁻¹ • projected m f)
    (heq_n : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      udot_n δ t + ν • viscousSobolev n (u δ t) (smooth _) (periodic _) +
        selfConvection n (u δ t) (smooth _) (periodic _) = δ⁻¹ • projected n f) :
    Tendsto (fun δ : ℝ => realize m (u δ δ)) (𝓝[>] 0)
      (𝓝 (realize m v + projected m f)) := by
  simpa only [mul_one, one_smul] using
    (trajectory_tendstoUniformlyOn m n hn hmn u udot_m udot_n f v hν hdiv
      htime_m htime_n hstart heq_m heq_n).tendsto_at
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)

end FlowAnalysis.DirectActuatorPulse
