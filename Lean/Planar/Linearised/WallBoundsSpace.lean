module

public import Planar.Linearised.WallBounds

/-! # Completion of smooth restrictions in the spatial derivative norm

The norm sees only the restriction to Ω. Smooth functions on the plane
can therefore have the same jet. A linear map bounded in the jet norm
respects this equivalence, hence extends uniquely to the closure.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) (m : ℕ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 450000

def space := (jet dom m).range.topologicalClosure

abbrev State := ↥(space dom m)

instance : CompleteSpace (State dom m) :=
  (jet dom m).range.isClosed_topologicalClosure.completeSpace_coe

def inclusion : (jet dom m).range →ₗᵢ[ℝ] State dom m where
  toLinearMap := Submodule.inclusion (jet dom m).range.le_topologicalClosure
  norm_map' _ := rfl

theorem inclusion_dense : DenseRange (inclusion dom m) :=
  (denseRange_inclusion_iff (jet dom m).range.le_topologicalClosure).mpr (fun _ h => h)

def ofSmooth : Smooth →ₗ[ℝ] State dom m :=
  (inclusion dom m).toLinearMap.comp (jet dom m).rangeRestrict

theorem ofSmooth_norm (v : Smooth) : ‖ofSmooth dom m v‖ = ‖jet dom m v‖ := rfl

theorem onto : Function.Surjective (jet dom m).rangeRestrict := by
  rintro ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

theorem dense : DenseRange (ofSmooth dom m) :=
  (inclusion_dense dom m).comp (onto dom m).denseRange (inclusion dom m).continuous

/-- The physical scalar, obtained by evaluating the order-zero term. -/
def scalar : State dom m →L[ℝ] Scalar Ω :=
  let L := (continuousMultilinearCurryFin0 ℝ Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (L.compLpL 2 μΩ).comp ((PiLp.proj 2 (fun j : Fin (m+1) =>
    Lp (Plane [×(j:ℕ)]→L[ℝ] ℝ) 2 μΩ) 0).comp (space dom m).subtypeL)

theorem scalar_ae (v : Smooth) : ⇑(scalar dom m (ofSmooth dom m v)) =ᵐ[μΩ] v.val := by
  let L := (continuousMultilinearCurryFin0 ℝ Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he := L.coeFn_compLp (order dom 0 v)
  filter_upwards [he,order_ae dom 0 v] with x hx hv
  change L.compLp (order dom 0 v) x = v.val x
  rw [hx,hv]
  change iteratedFDeriv ℝ 0 v.val x 0 = _
  rw [iteratedFDeriv_zero_apply]

private theorem section_exists {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (J : U →ₗ[ℝ] V) (hj : Function.Surjective J) :
    ∃ g : V →ₗ[ℝ] U, J.comp g = LinearMap.id :=
  J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)

/-- A representative on the smooth image is used only to obtain a
linear extension. Well-definedness follows from the bound on differences. -/
theorem extension (T : Smooth →ₗ[ℝ] Smooth) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v, ‖jet dom m (T v)‖ ≤ C * ‖jet dom m v‖) :
    ∃ R : State dom m →L[ℝ] State dom m,
      ‖R‖ ≤ C ∧ ∀ v, R (ofSmooth dom m v) = ofSmooth dom m (T v) := by
  let J := jet dom m
  let F := ofSmooth dom m
  obtain ⟨g,hg⟩ := section_exists J.rangeRestrict (onto dom m)
  have he (x : J.range) : J (g x) = x.val :=
    congrArg Subtype.val (LinearMap.ext_iff.mp hg x)
  let L := (F.comp (T.comp g)).mkContinuous C (fun x => by
    change ‖J (T (g x))‖ ≤ C * ‖x‖
    have h : ‖J (T (g x))‖ ≤ C * ‖J (g x)‖ := hb _
    rwa [he] at h)
  let e := (inclusion dom m).toContinuousLinearMap
  let R := L.extend e
  have hr (v : Smooth) : R (F v) = F (T v) := by
    have hh : R (F v) = F (T (g (J.rangeRestrict v))) :=
      L.extend_eq (e := e) (inclusion_dense dom m) (inclusion dom m).isometry.isUniformInducing _
    rw [hh]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub]
    apply norm_le_zero_iff.mp
    apply (hb _).trans
    rw [map_sub,he]
    change C * ‖J v - J v‖ ≤ 0
    simp
  refine ⟨R,ContinuousLinearMap.opNorm_le_bound _ hc ?_,hr⟩
  intro x
  refine (dense dom m).induction_on x (isClosed_le R.continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro v
  change ‖R (F v)‖ ≤ C * ‖F v‖
  rw [hr]
  exact hb v

end Planar.Linearised.Wall.Sobolev
