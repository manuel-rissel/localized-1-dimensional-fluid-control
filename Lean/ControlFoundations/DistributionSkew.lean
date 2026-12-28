module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionLocal
public import ControlFoundations.AdjointSpatial
public import FlowAnalysis.LinearizedProjectionBounds

/-!
# Skew-adjoint components of the periodic Biot–Savart operator

The integral of the mixed convection of two solenoidal fields vanishes.
The curl decomposition of that convection therefore gives skew symmetry
against smooth scalar tests. Both constant Fourier modes are included.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionSkew

open Set MeasureTheory FlowAnalysis RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity
open PhysicalPhaseSpace PhysicalControlMomentum TorusSobolev CoreTransportSobolev
open GlobalVectorCalculus LocalTorusForcing TorusFourier LinearizedProjectionBounds
open AdjointScalar AdjointSpatial AdjointMean DistributionAffine

attribute [local irreducible] TorusSobolev.HasOrder
abbrev Plane := ℝ × ℝ

def product (q : scalars) (u : SmoothField) : SmoothField :=
  ⟨fun p => (q : Plane → ℝ) p • (u : Plane → Plane) p, q.property.1.smul (smooth u),
   fun p k => by simp only [q.property.2,periodic u]⟩

theorem product_apply (q : scalars) (u : SmoothField) (x : Plane) :
    (product q u : Plane → Plane) x = (q : Plane → ℝ) x • (u : Plane → Plane) x := rfl

theorem product_curl_velocity (q : scalars) (u : SmoothField) :
    product (curl (velocity q)) u = product q u - AdjointScalar.mean q • u := by
  apply Subtype.ext
  funext x
  rw [product_apply,curl_velocity,sub_smul]
  rfl

theorem mean_curl_velocity (q : scalars) (u : SmoothField) (hu : physicalMean u = 0) :
    physicalMean (product (curl (velocity q)) u) = physicalMean (product q u) := by
  change average _ = average _
  change average u = 0 at hu
  rw [product_curl_velocity,map_sub,map_smul,hu,smul_zero,sub_zero]

theorem mean_spin (u v : SmoothField) :
    physicalMean (spin u v) = quarterTurnCLM (physicalMean (product (curl u) v)) := by
  have hi := continuous_integrable _ (smooth (product (curl u) v)).continuous
  unfold physicalMean
  rw [← quarterTurnCLM.integral_comp_comm hi]
  refine setIntegral_congr_fun (Periodization.isCompact_cell 1).measurableSet (fun x _ => ?_)
  rw [product_apply,map_smul]
  rfl

theorem mixed_zero (u v : SmoothField) (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields) :
    physicalMean (spin u v + spin v u : SmoothField) = 0 := by
  apply (momentum_realize_zero_iff 0 _).mp
  rw [← momentum_projection,← spin_project_mixed]
  exact ActuatorMean.projectedMixed_mean_zero 0 u v (smooth _) (smooth _)
    (periodic _) (periodic _) hu hv

theorem skew (ζ q : scalars) :
    physicalMean (product ζ (velocity q)) = -physicalMean (product q (velocity ζ)) := by
  have hz := mixed_zero _ _ (velocity_div ζ) (velocity_div q)
  rw [show physicalMean (spin (velocity ζ) (velocity q) + spin (velocity q) (velocity ζ) :
        SmoothField) = physicalMean (spin (velocity ζ) (velocity q)) +
        physicalMean (spin (velocity q) (velocity ζ)) from map_add average _ _,
      mean_spin,mean_spin,mean_curl_velocity ζ _ (velocity_mean q),
      mean_curl_velocity q _ (velocity_mean ζ),← map_add] at hz
  apply eq_neg_of_add_eq_zero_left
  have h₁ := congrArg Prod.snd hz
  have h₂ := congrArg Prod.fst hz
  simp only [quarterTurnCLM_apply,quarterTurn,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem skew_curl (Y : SmoothField) (hY : Y ∈ solenoidalFields) (hz : physicalMean Y = 0)
    (q : scalars) :
    physicalMean (product (curl Y) (velocity q)) = -physicalMean (product q Y) := by
  have he := velocity_unique (curl Y) Y hY hz (fun x => by rw [mean_curl,sub_zero]; rfl)
  rw [skew,← he]


theorem support_product (q : scalars) (u : SmoothField) :
    support (product q u) ⊆ scalarSupport q := by
  apply support_descend _ (support_closed (encode q))
  refine Subset.trans ?_ (support_lift (encode q))
  apply closure_mono
  intro p hp hz
  have hq : (q : Plane → ℝ) p = 0 := congrArg Prod.fst hz
  apply hp
  rw [product_apply,hq,zero_smul]

theorem scalarSupport_curl (u : SmoothField) : scalarSupport (curl u) ⊆ support u := by
  apply support_descend (encode (curl u)) (support_closed u)
  refine Subset.trans ?_ ((planarCurl_tsupport_subset u).trans (support_lift u))
  apply closure_mono
  intro p hp hz
  exact hp (Prod.ext hz rfl)

theorem support_curl_leray (h v : SmoothField) :
    support (product (curl (lerayField h)) v) ⊆ support h := by
  rw [curl_leray]
  exact (support_product _ _).trans (scalarSupport_curl h)

end ControlFoundations.DistributionSkew
