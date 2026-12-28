module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointHomogeneous
public import ControlFoundations.AdjointTests
public import ControlFoundations.ForcedSpace
public import ControlFoundations.AdjointSpatial

/-!
# Invariance at arbitrary fractions of a signed flow

The same localized sources give both the velocity and its Euler
self-interaction. Rescaling time on the unit interval permits applying
the linearized evolution to a test at any intermediate time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointStable
open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace PhysicalQuadratic CoreTransportSobolev
open AdjointTests AdjointHomogeneous LocalizedProjectedSpanning
open ForcedSpace Families PhysicalControlMomentum

attribute [local irreducible] TorusSobolev.HasOrder
variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- Time-one invariance, the conclusion of the fast affine control argument. -/
def Preserves (m : ℕ) (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ (Y : SmoothField) (W : ℝ → SmoothField), Y ∈ solenoidalFields →
    selfConvection m Y (smooth _) (periodic _) ∈ A →
    realize m Y ∈ A → realize m (W 0) ∈ A →
    (∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields) →
    (∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s) →
    physicalMean (W 1) = 0 → realize m (W 1) ∈ A

theorem scaled_convection (Y : SmoothField) (r : ℝ)
    (hB : selfConvection m Y (smooth _) (periodic _) ∈ A) :
    selfConvection m (r • Y : SmoothField) (smooth _) (periodic _) ∈ A := by
  have he : selfConvection m (r • Y : SmoothField) (smooth _) (periodic _) =
      r ^ 2 • selfConvection m Y (smooth _) (periodic _) :=
    selfConvection_smul m Y (smooth _) (periodic _) r
  rw [he]
  exact A.smul_mem _ hB

theorem scaled_realize (Y : SmoothField) (r : ℝ) (h : realize m Y ∈ A) :
    realize m (r • Y) ∈ A := by rw [map_smul]; exact A.smul_mem _ h

theorem on_interval (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (hB : selfConvection m Y (smooth _) (periodic _) ∈ A) (ha : realize m Y ∈ A)
    (z : SmoothField) (hz : z ∈ solenoidalFields) (haz : realize m z ∈ A)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : realize m (U Y hY z r) ∈ A := by
  have hz₀ : realize m (U Y hY z (r*0)) ∈ A := by
    rw [mul_zero,initial Y hY z hz]
    exact haz
  have hm : physicalMean (U Y hY z (r*1)) = 0 :=
    (AdjointHomogeneous.mean _ _ _ _).trans (hzero z haz)
  have hb := h (r • Y) (fun t => U Y hY z (r*t)) (solenoidalFields.smul_mem _ hY)
    (scaled_convection _ _ hB) (scaled_realize _ _ ha) hz₀
    (fun _ _ => sol _ _ _ _) (rescaled Y hY z hz r hr) hm
  rwa [mul_one] at hb

theorem source_invariant (h : Preserves m A)
    (hzero : ∀ z : SmoothField, realize m z ∈ A → physicalMean z = 0)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (s : Source ω) (t : ℝ)
    (hY : t • lerayField (source s) ∈ solenoidalFields) :
    ∀ z : SmoothField, z ∈ solenoidalFields → realize m z ∈ A →
      ∀ r ∈ Icc (0:ℝ) 1, realize m (U _ hY z r) ∈ A :=
  on_interval h hzero _ hY
    (scaled_convection _ _ (AdjointSpatial.self_mem hloc _ (source_support s)))
    (scaled_realize _ _ (source_mem hloc s))

end ControlFoundations.AdjointStable
