module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFreeEvolution
public import FlowAnalysis.ShiftedRemainderEstimate
public import FlowAnalysis.PhysicalPhaseSpace

@[expose] public section

/-!
# The shifted-free pulse limit from physical free evolution

The large initial translation and its remainder are constructed from the
actual physical free curve. All remainder equations, initial cancellations,
and high bounds are consequently conclusions of proved estimates.
The standard free-evolution data are explicit parameters.

The result includes uniform convergence of the entire rescaled remainder
to its affine comparison path, and the actual quadratic endpoint word limit.
No pulse limit, high bound on the unknown curve, or available-increment
conclusion is included in the standard evolution interface.
-/

noncomputable section

namespace FlowAnalysis.PhysicalFreePulse

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic
open ShiftedRemainderFromFree ShiftedRemainderEstimate ShiftedHighBound
open PhysicalPulseBounds QuadraticAvailability
open scoped Topology

abbrev Plane := ℝ × ℝ

def shiftedInitial (v ζ : SmoothField) (δ : ℝ) : SmoothField :=
  v + (Real.sqrt δ)⁻¹ • ζ

theorem shiftedInitial_divergence (v ζ : SmoothField) (δ : ℝ)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hζ : ∀ x, divergence (ζ : Plane → Plane) x = 0) (x : Plane) :
    divergence (shiftedInitial v ζ δ : Plane → Plane) x = 0 := by
  unfold shiftedInitial
  rw [ShiftedRemainderFromFree.divergence_add,
    ShiftedRemainderFromFree.divergence_smul, hv x, hζ x, mul_zero, add_zero]

variable {ν : ℝ} (D : SmoothFreeEvolution.Data ν)

/-- One actual physical curve is evaluated at the large shifted initial
velocity; no remainder family is supplied independently. -/
def physicalCurve (v ζ : SmoothField) (δ : ℝ) : ℝ → SmoothField :=
  D.curve (shiftedInitial v ζ δ)

def pulseRemainder (v ζ : SmoothField) (δ : ℝ) : ℝ → SmoothField :=
  remainder ζ (physicalCurve D v ζ δ) (Real.sqrt δ)

@[simp] theorem physicalCurve_initial (v ζ : SmoothField) (δ : ℝ) :
    physicalCurve D v ζ δ 0 = v + (Real.sqrt δ)⁻¹ • ζ := D.initial _

@[simp] theorem pulseRemainder_initial (v ζ : SmoothField) (δ : ℝ) :
    pulseRemainder D v ζ δ 0 = v :=
  remainder_initial ζ v _ _ (physicalCurve_initial D v ζ δ)

/-- The fixed-data affine error estimate is instantiated at the actual free
solution, including its true initial datum and both Sobolev equations. -/
theorem affine_error_le (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (v ζ : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hζ : ∀ x, divergence (ζ : Plane → Plane) x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hsmall : δ ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      ‖realize m (pulseRemainder D v ζ δ r) -
        (realize m v - r • selfConvection m ζ (smooth ζ) (periodic ζ))‖ ≤
      Real.sqrt δ * shiftedConstant m ν ‖realize (m + 2) ζ‖
        (shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖) := by
  have hi := shiftedInitial_divergence v ζ δ hv hζ
  exact affine_error_le_of_physical_free_sqrt m n hn hmn ζ v
    (physicalCurve D v ζ δ) hδ hν hζ (D.divergence _ hi)
    (physicalCurve_initial D v ζ δ) hsmall
    (fun t ht => (D.hasDerivAt _ hi m t ht.1).differentiableAt)
    (fun t ht => (D.hasDerivAt _ hi n t ht.1).differentiableAt)
    (fun t ht => SmoothFreeEvolution.residual_eq_zero D m _ hi t ht.1)
    (fun t ht => SmoothFreeEvolution.residual_eq_zero D n _ hi t ht.1)

/-- The whole rescaled actual remainder converges uniformly in the desired
Sobolev topology; the rate and its smallness threshold come from fixed data. -/
theorem pulseRemainder_tendstoUniformlyOn (m : ℕ) (v ζ : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hζ : ∀ x, divergence (ζ : Plane → Plane) x = 0) (hν : 0 ≤ ν) :
    TendstoUniformlyOn (fun δ r => realize m (pulseRemainder D v ζ δ r))
      (fun r => realize m v - r • selfConvection m ζ (smooth ζ) (periodic ζ))
      (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  let n := max 4 (m + 2)
  let K := shiftedConstant m ν ‖realize (m + 2) ζ‖
    (shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt₀ : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    simpa only [Real.sqrt_zero] using
      hsqrt₀.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖ :=
    (hid.eventually (Iio_mem_nhds (shiftedThreshold_pos n ζ (smooth ζ) (periodic ζ) ν _))).mono
      (fun _ h => h.le)
  apply ScaledEstimates.tendstoUniformlyOn_of_norm_error_bound (K := K) hsqrt
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hsmall
  exact affine_error_le D m n (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    v ζ hv hζ hδ hν hsmall

/-- The quadratic word is precisely the endpoint of the extracted remainder
when the supplied endpoint map agrees with the actual physical free curve. -/
theorem quadraticWord_eq_endpoint (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (v ζ : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hζ : ∀ x, divergence (ζ : Plane → Plane) x = 0) {δ : ℝ} (hδ : 0 < δ) :
    quadraticWord Φ δ (realize m ζ) (realize m v) =
      realize m (pulseRemainder D v ζ δ 1) := by
  apply quadraticWord_eq_extracted_endpoint m ζ v (physicalCurve D v ζ δ) Φ hδ
    (physicalCurve_initial D v ζ δ)
  change Φ δ (realize m (D.curve (shiftedInitial v ζ δ) 0)) = _
  rw [D.initial]
  exact hΦ δ hδ.le _ (shiftedInitial_divergence v ζ δ hv hζ)

/-- The shifted-free limit follows from the physical free-evolution
interface and endpoint identification. -/
theorem quadraticWord_tendsto (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (v ζ : SmoothField)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hζ : ∀ x, divergence (ζ : Plane → Plane) x = 0) (hν : 0 ≤ ν) :
    Tendsto (fun δ => quadraticWord Φ δ (realize m ζ) (realize m v))
      (𝓝[>] 0) (𝓝 (realize m v - selfConvection m ζ (smooth ζ) (periodic ζ))) := by
  have h := (pulseRemainder_tendstoUniformlyOn D m v ζ hv hζ hν).tendsto_at
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  simp only [one_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (quadraticWord_eq_endpoint D m Φ hΦ v ζ hv hζ hδ).symm

/-- The universal physical shifted-limit hypothesis used by the checked
availability theorem is discharged. Solenoidality of an available smooth
shift is derived from actual endpoint solenoidality and closure. -/
theorem hasPhysicalShiftedLimit (m : ℕ)
    (S : Reachability (Sobolev (m : ℝ)))
    (hS : S.smooth ≤ PhysicalPhaseSpace.smoothStates m)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ) (hν : 0 ≤ ν) :
    PhysicalAvailability.HasPhysicalShiftedLimit m S Φ := by
  intro x hx ζ hζ hζp havailable
  obtain ⟨v, hv, rfl⟩ := hS hx
  let z : SmoothField := ⟨ζ, hζ, hζp⟩
  have hz : ∀ p, divergence (z : Plane → Plane) p = 0 :=
    PhysicalPhaseSpace.available_smooth_divergence_zero m S hS z havailable
  exact quadraticWord_tendsto D m Φ hΦ v z hv hz hν

end FlowAnalysis.PhysicalFreePulse
