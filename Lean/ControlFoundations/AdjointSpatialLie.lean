module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointSpatial
public import ControlFoundations.AdjointPushLie
public import ControlFoundations.AdjointMean

/-!
# The adjoint transport identity modulo local forces

The Lie derivative and mixed convection both contain the curl of the
transported one-form. The smooth Leray projection preserves this curl.
The remaining terms contain only the curl of the driving field or the
curl of the local correction to the mean.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointSpatial

open Set FlowAnalysis RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity
open CoreTransportSobolev PhysicalControlMomentum PhysicalPhaseSpace TorusSobolev
open PeriodicStationarity GlobalVectorCalculus LinearizedVorticity
open PhysicalStress LocalTorusForcing TorusFourier AdjointPush AdjointMean

attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {ω : Set Torus}

theorem skew (L : Plane →L[ℝ] Plane) (w : Plane) :
    transpose L w + ((L (1,0)).2 - (L (0,1)).1) • quarterTurn w = L w := by
  conv_rhs => rw [clm_apply_coordinates]
  apply Prod.ext <;> simp [transpose,quarterTurn,smul_eq_mul] <;> ring

theorem lie_add_spin (Y F : SmoothField) (p : Plane) :
    (lie Y F : Plane → Plane) p + (spin Y F : Plane → Plane) p = physicalMixed Y F p := by
  have h := (smooth Y).differentiable (by simp) p
  have he : planarCurl Y p = (fderiv ℝ (Y : Plane → Plane) p (1,0)).2 -
      (fderiv ℝ (Y : Plane → Plane) p (0,1)).1 := by
    simp only [planarCurl,directional,fderiv.fst h,fderiv.snd h,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
  change (lie Y F : Plane → Plane) p + planarCurl Y p • quarterTurn ((F : Plane → Plane) p) = _
  rw [lie_apply,he,add_assoc,skew]
  rfl

theorem lie_eq (Y F : SmoothField) : lie Y F = crossGradient Y F + spin F Y := by
  apply Subtype.ext
  funext p
  have h := lie_add_spin Y F p
  rw [physicalMixed_eq_gradient_curl ((smooth Y).differentiable (by simp) p)
    ((smooth F).differentiable (by simp) p),add_right_comm] at h
  exact add_right_cancel h

theorem project_lie (m : ℕ) (Y F : SmoothField) :
    projection (m:ℝ) (realize m (lie Y F)) = projection (m:ℝ) (realize m (spin F Y)) := by
  rw [lie_eq,map_add,map_add,project_crossGradient,zero_add]

/-- For v = P(F - b), the entire discrepancy is the projection of
curl b times JY minus curl Y times Jv. -/
def defect (Y F b : SmoothField) : SmoothField :=
  spin b Y - spin Y (lerayField (F-b))

theorem project_defect (m : ℕ) (Y F b : SmoothField) :
    projection (m:ℝ) (realize m (lie Y F)) -
      projectedMixed m Y (lerayField (F-b)) (smooth _) (smooth _) (periodic _) (periodic _) =
    projection (m:ℝ) (realize m (defect Y F b)) := by
  rw [project_lie,spin_project_mixed,spin_leray,spin_sub,
    ← map_sub (projection (m:ℝ)),← map_sub (realize m)]
  unfold defect
  congr 2
  abel

theorem defect_mean (Y F b : SmoothField) (hY : Y ∈ solenoidalFields) :
    physicalMean (defect Y F b) = physicalMean (lie Y F) := by
  apply physicalMean_eq_of_momentum_eq 0
  have hz : momentum 0 (projectedMixed 0 Y (lerayField (F-b)) (smooth _) (smooth _)
      (periodic _) (periodic _)) = 0 :=
    ActuatorMean.projectedMixed_mean_zero 0 Y (lerayField (F-b)) (smooth _) (smooth _)
      (periodic _) (periodic _) hY (lerayField_divergence (F-b))
  rw [← momentum_projection,← project_defect,map_sub,hz,sub_zero,momentum_projection]

theorem defect_support (h F b : SmoothField) :
    support (defect (lerayField h) F b) ⊆ support b ∪ support h := by
  unfold defect
  rw [spin_leray]
  exact (support_sub _ _).trans (union_subset_union (support_spin _ _) (support_spin _ _))

theorem centered_lie_mem (hA : SmoothFamily.LocalForcingAvailable m A ω)
    (d : NormalizedLocalizedBump.Data ω) (h : SmoothField)
    (hs : tsupport (quotient h (smooth h) (periodic h)) ⊆ ω) (F : SmoothField) :
    projection (m:ℝ) (realize m (center d (lie (lerayField h) F))) -
      projectedMixed m (lerayField h) (lerayField (center d F))
        (smooth _) (smooth _) (periodic _) (periodic _) ∈ A := by
  let b := bump d (physicalMean F)
  let W := defect (lerayField h) F b
  have hsW : support W ⊆ ω :=
    (defect_support h F b).trans (union_subset (bump_support d _) hs)
  have hW := hA _ (support_center d W hsW) (mean_center d W)
  have hm : physicalMean W = physicalMean (lie (lerayField h) F) :=
    defect_mean _ _ _ (lerayField_divergence h)
  rw [center_eq d W,hm,map_sub,map_sub] at hW
  unfold W at hW
  rw [← project_defect] at hW
  rw [center_eq d (lie _ _),map_sub,map_sub,sub_right_comm]
  exact hW

end ControlFoundations.AdjointSpatial
