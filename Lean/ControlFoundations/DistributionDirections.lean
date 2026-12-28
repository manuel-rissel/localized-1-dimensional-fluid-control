module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionAdmissible
public import ControlFoundations.DistributionEquation
public import ControlFoundations.DistributionRigidity
public import ControlFoundations.LocalLift

/-!
# Realizing an accessible spanning family by balanced vorticities

Lift each smooth zero-mean source in a small ball to a compact planar
vector test. Its curl has the three vanishing moments and Biot–Savart
recovers the projected source. The nonlinear moment calculation supplies
the quadratic velocity term needed for the affine evolution.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionDirections

open Set FlowAnalysis TorusFourier TorusSobolev RealSmoothSobolev PhysicalMean
open PhysicalMeanZeroDensity PhysicalPhaseSpace LocalTorusForcing
open AdjointScalar AdjointMean AdjointStable AdjointTests
open DistributionAffine DistributionAdmissible DistributionEquation
open DistributionVortex DistributionRigidity LocalLift
open LocalizedProjectedSpanning (Source)
open KillingRigidity (localTests)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ω : Set Torus} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}
    {O : Set (ℝ × ℝ)}

def of_balanced (hO : IsOpen O) (hc : IsPreconnected O) (hn : O.Nonempty)
    (hsub : toTorus '' O ⊆ ω) (hA : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hloc : SmoothFamily.LocalForcingAvailable m A ω) (φ : localTests O)
    (hφ : LocalMoments.Balanced φ) : Direction ω A where
  field := velocity (per O φ)
  sol := velocity_div _
  mean_zero := velocity_mean _
  localized := by
    have he : curl (velocity (per O φ)) = per O φ := by
      apply Subtype.ext
      funext x
      rw [curl_velocity,per_mean,hφ.1,sub_zero]
    rw [he]
    exact (per_support _ φ).trans hsub
  available := velocity_mem hO hc hn hsub hA hloc φ hφ
  quadratic := selfConvection_mem hO hc hn hsub hA hloc φ

theorem family (hA : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hloc : SmoothFamily.LocalForcingAvailable m A ω)
    (ho : IsOpen ω) (hne : ω.Nonempty) :
    ∃ V : Set Torus, IsOpen V ∧ V.Nonempty ∧ V ⊆ ω ∧
      ∀ s : Source V, ∃ Z : Direction ω A, Y Z = lerayField (source s) := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨c,rfl⟩ := toTorus_surjective p
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (ho.preimage toTorus_continuous) c hp
  let R := min δ (1/3)
  have hpos : 0 < R := lt_min hδ (by norm_num)
  have hR : R < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let r := R / 2
  have hr : 0 < r := half_pos hpos
  have hrR : r < R := half_lt_self hpos
  let O := Metric.ball c R
  have hsub : toTorus '' O ⊆ ω :=
    image_subset_iff.mpr ((Metric.ball_subset_ball (min_le_left _ _)).trans hb)
  refine ⟨toTorus '' Metric.ball c r,
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball,
    ⟨_,_,Metric.mem_ball_self hr,rfl⟩,
    (Set.image_mono (Metric.ball_subset_ball hrR.le)).trans hsub,?_⟩
  intro s
  let F := source s
  have hsupport := (source_support s).trans (Set.image_mono Metric.ball_subset_closedBall)
  let f := LocalLift.lift hr hrR c (F : (ℝ × ℝ) → (ℝ × ℝ))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := lift_contDiff hr hrR c (smooth F)
  have hc : HasCompactSupport f := lift_hasCompactSupport hr hrR c F
  have hfs : tsupport f ⊆ O := lift_tsupport_subset_ball hr hrR c F
  have hper := periodize_lift hr hrR hR c F hsupport
  let v := vectorTestOfSmoothCompact hf hc hfs
  have hmean : (∫ p, vectorField v p) = 0 :=
    (integral_lift hr hrR hR c F hsupport).trans (source_mean s)
  obtain ⟨hx,hy⟩ := (zero_integral_iff_component_integrals_zero v).mp hmean
  refine ⟨of_balanced Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ⟨_,Metric.mem_ball_self hpos⟩ hsub hA hloc _ (balanced_curl v hx hy),?_⟩
  apply realize_injective m
  change realize m (velocity (per O (localCurl v))) = _
  rw [velocity_of_curl m v hx hy,realize_lerayField]
  exact PhysicalPeriodicLocalUniversality.forcing_eq_projection_realize m f hf hc hfs F hper

end ControlFoundations.DistributionDirections
