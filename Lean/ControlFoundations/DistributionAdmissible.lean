module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionNonlinear
public import ControlFoundations.DistributionPairing
public import ControlFoundations.LocalMoments

/-!
# Admissible velocities and their projected nonlinear terms

The control region may contain only the image of the given open chart.
For a separating functional the localized curl identity holds on that
image. Its affine form kills the chart tests of zero mass and first
moments. The same argument applies to the vorticity of the nonlinear
term, whose moments vanish by the skew-adjoint calculation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAdmissible

open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev LocalTorusForcing
open PhysicalMean PhysicalMeanZeroDensity PhysicalQuadratic
open KillingRigidity (localTests)
open AdjointScalar DistributionAffine DistributionNonlinear

attribute [local irreducible] TorusSobolev.HasOrder

variable {O : Set (ℝ × ℝ)} {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

theorem chart_curl (hO : IsOpen O) (hn : O.Nonempty) (hsub : toTorus '' O ⊆ ω)
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) {L : Sobolev (m:ℝ) →L[ℝ] ℝ}
    (hL : ∀ y ∈ A, L y = 0) : ∃ l, Local (toTorus '' O) (psi m L) l := by
  have hi : IsOpen (toTorus '' O) :=
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap O hO
  let d := NormalizedLocalizedBump.ofOpen hi (hn.image toTorus)
  have ha : SmoothFamily.LocalForcingAvailable m A (toTorus '' O) :=
    fun f hs => hloc f (hs.trans hsub)
  exact ⟨_,DistributionPairing.local_curl ha d (fun _ _ hy => hL _ hy)⟩

/-- Biot–Savart recovers an available velocity from every balanced chart test. -/
theorem velocity_mem (hO : IsOpen O) (hc : IsPreconnected O) (hn : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (hA : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) (φ : localTests O)
    (hφ : LocalMoments.Balanced φ) : realize m (velocity (per O φ)) ∈ A := by
  apply (Separation.mem_iff_all_annihilators_vanish A hA _).mpr
  intro L hL
  obtain ⟨l,hl⟩ := chart_curl hO hn hsub hloc hL
  exact vanishes_of_moments hO hc hn (Subset.refl _) hl φ hφ.1 hφ.2.1 hφ.2.2

/-- The quadratic term belongs to the same space even without balance of φ. -/
theorem selfConvection_mem (hO : IsOpen O) (hc : IsPreconnected O) (hn : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (hA : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) (φ : localTests O) :
    selfConvection m (velocity (per O φ)) (smooth _) (periodic _) ∈ A := by
  apply (Separation.mem_iff_all_annihilators_vanish A hA _).mpr
  intro L hL
  obtain ⟨l,hl⟩ := chart_curl hO hn hsub hloc hL
  have he := convection_vanishing hO hc hn (Subset.refl _) hl φ
  rw [convection,curl_leray,psi_curl,correctedField,
    AdjointSpatial.self_mean _ (velocity_div _),map_zero,sub_zero,
    realize_lerayField,AdjointSpatial.spin_project_self] at he
  exact he

end ControlFoundations.DistributionAdmissible
