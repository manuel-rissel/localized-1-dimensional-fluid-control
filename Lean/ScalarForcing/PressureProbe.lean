module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.MixedTest
public import ControlFoundations.LocalInteraction

/-!
# The projected pressure probe

Write Y = P(e₁ ∂₁φ) in the translated chart. The sign in the
Biot–Savart formula is negative because the curl of the first
coordinate source is −∂₁∂₂φ.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalPhaseSpace PhysicalQuadratic PhysicalMeanZeroDensity
open DistributionVortex DistributionAffine2D KillingRigidity DistributionAffine
open DistributionRigidity AdjointScalar

attribute [local irreducible] TorusSobolev.HasOrder

variable {D : Set (ℝ × ℝ)}

/-- The first-coordinate pressure probe, with projection on the torus. -/
def pressureProbe (φ : localTests D) : SmoothField := lerayField (vector (stressXX D φ))

theorem pressureProbe_eq (φ : localTests D) :
    pressureProbe φ = -velocity (per D (LocalMoments.mixed φ)) := by
  have hc : localCurl (stressXX D φ) = -LocalMoments.mixed φ := by
    simp only [localCurl,stressXX,map_zero,zero_sub,LocalMoments.mixed]
  obtain ⟨h₁,h₂⟩ := stressXX_component_integrals_zero D φ
  have he := velocity_curl_eq_leray (vector (stressXX D φ))
  rw [vector_curl,hc,map_neg,map_neg,vector_mean,h₁,h₂,
    show ((0:ℝ), (0:ℝ)) = 0 from rfl,map_zero,sub_zero] at he
  exact he.symm

theorem pressureProbe_solenoidal (φ : localTests D) : pressureProbe φ ∈ solenoidalFields := by
  rw [pressureProbe_eq]
  exact solenoidalFields.neg_mem (velocity_div _)

theorem pressureProbe_quadratic (m : ℕ) (φ : localTests D) :
    LocalInteraction.quadratic m (pressureProbe φ) =
      LocalInteraction.quadratic m (velocity (per D (LocalMoments.mixed φ))) := by
  rw [pressureProbe_eq]
  let U := velocity (per D (LocalMoments.mixed φ))
  have he : LocalInteraction.quadratic m ((-1 : ℝ) • U) =
      (-1 : ℝ)^2 • LocalInteraction.quadratic m U :=
    selfConvection_smul m U (smooth _) (periodic _) _
  rw [show (-1:ℝ) • U = -U from neg_one_smul ℝ U, neg_sq,one_pow,one_smul] at he
  exact he

theorem pressureProbe_nonconstant {r : ℝ} (hr : 0 < r) (hs : r < 1/10)
    (φ : localTests D)
    (hsupp : tsupport (φ : SchwartzMap (ℝ × ℝ) ℝ) ⊆ Metric.closedBall 0 r)
    (hφ : 0 < integralFunctional D φ) (c : ℝ × ℝ)
    (hc : ∀ p : ℝ × ℝ, r < ‖p‖ → ‖p‖ < 1/2 →
      (pressureProbe φ : (ℝ × ℝ) → (ℝ × ℝ)) p = c) : False := by
  apply mixed_velocity_nonconstant hr hs φ hsupp hφ (-c)
  intro p hp hp'
  have he := hc p hp hp'
  rw [pressureProbe_eq] at he
  exact (neg_eq_iff_eq_neg.mp he)

end ControlFoundations.ScalarForcing
