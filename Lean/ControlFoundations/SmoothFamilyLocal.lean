module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilySpace
public import ControlFoundations.CircularReduction

/-! # Local forcing by smooth test functions -/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open LensRotation PhysicalTranslatedInteractions TranslatedInteractions
open CoreTransportSobolev PhysicalPhaseSpace DistributionVortex DistributionAffine2D
open KillingRigidity CircularReduction
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

def Motion (M : Submodule ℝ (Sobolev (m:ℝ))) {a : ℝ} (ha : 0 < a) : Prop :=
  ∀ t : ℝ, ∀ z ∈ Metric.ball (center a t) (a/100),
    realize m (Profiles.composite (show 0 < a/50 by positivity)
      (show 0 < a/1000 by positivity) (anchor a t) z) ∈ M

open LocalTorusForcing TorusFourier PhysicalMean LocalLift

/-- The physical force before projection is supported on the indicated
open subset of the quotient torus. -/
def LocalForcingAvailable (m : ℕ) (M : Submodule ℝ (Sobolev (m:ℝ))) (ω : Set Torus) : Prop :=
  ∀ f : SmoothField, tsupport (quotient f (smooth f) (periodic f)) ⊆ ω →
    physicalMean f = 0 → projection (m:ℝ) (realize m f) ∈ M

end ControlFoundations.SmoothFamily
