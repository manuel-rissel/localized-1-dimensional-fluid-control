module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedGeometry
public import ControlFoundations.AdjointSpatial
public import ControlFoundations.LocalLift
public import ControlFoundations.DistributionRigidityLens
public import ControlFoundations.DistributionRigidityPotential
public import ControlFoundations.SmoothScalarTopology

/-! # Translation of local forcing directions -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedGeometry

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic RotationEquations RotationPlane
open RotationDistances CircularReduction
open SmoothFamily (LocalForcingAvailable)

attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}
set_option maxHeartbeats 750000

open LocalTorusForcing TorusFourier PhysicalMean LocalLift

open PhysicalTranslation

theorem translated_local (z : ℝ × ℝ)
    {ω : Set Torus} (hlocal : LocalForcingAvailable m (pull z A) ω) :
    LocalForcingAvailable m A ((fun q => q - toTorus z) ⁻¹' ω) := by
  intro f hs hm
  have hs' : tsupport (quotient (PhysicalTranslation.translate (-z) f) (smooth _) (periodic _)) ⊆ ω := by
    let V := tsupport (quotient f (smooth _) (periodic _))
    have hpre : tsupport (quotient (PhysicalTranslation.translate (-z) f) (smooth _) (periodic _)) ⊆
        (fun q => q - toTorus (-z)) ⁻¹' V := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
      intro q hq
      obtain ⟨p,rfl⟩ := toTorus_surjective q
      change quotient (PhysicalTranslation.translate (-z) f) (smooth _) (periodic _) (toTorus p) ≠ 0 at hq
      change toTorus p - toTorus (-z) ∈ V
      rw [← TorusConvolution.toTorus_sub]
      apply subset_tsupport
      rw [quotient_toTorus,PhysicalTranslation.translate_apply] at hq
      change quotient f (smooth _) (periodic _) (toTorus (p - -z)) ≠ 0
      rwa [quotient_toTorus]
    intro q hq
    obtain ⟨p,rfl⟩ := toTorus_surjective q
    have hh := hs (hpre hq)
    change (toTorus p - toTorus (-z)) - toTorus z ∈ ω at hh
    rwa [← TorusConvolution.toTorus_sub,← TorusConvolution.toTorus_sub,sub_neg_eq_add,
      add_sub_cancel_right] at hh
  have h := hlocal (PhysicalTranslation.translate (-z) f) hs' ((translate_mean _ _).trans hm)
  change operator m z (projection (m:ℝ) (realize m (PhysicalTranslation.translate (-z) f))) ∈ A at h
  rwa [operator_projection,operator_realize,translate_neg_right] at h

end ControlFoundations.ForcedGeometry
