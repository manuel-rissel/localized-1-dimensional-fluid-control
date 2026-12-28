module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Field
public import Planar.Density

/-! # The physical profile in the tangent Sobolev space -/
@[expose] public section
noncomputable section
namespace Planar.Profile
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
variable {a : ℝ}

/-- Actual compactly supported H¹ jet of (2.1), with zero circulation. -/
theorem jet {Ω Γ ω : Set Plane} (dom : Domain Ω Γ) (hsub : ω ⊆ Ω) {z : Plane}
    (ha : 0 < a) (hω : ∀ x, sq (x-z) < (3*a)^2 → x ∈ ω) :
    ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] W a z) ∧ Interior.circulation w = 0 :=
  Interior.compact_jet dom (smooth ha z) (compact ha z)
    ((localized ha hω).trans hsub) (solenoidal ha z)

end Planar.Profile
