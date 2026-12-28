module
public import SingleControl.PressureTotal
public import SingleControl.DriftCompareMultipliers

/-! # The kinetic pressure correction in physical coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

open Wall.Kinetic
variable {T : ℝ} {u : ℝ → H1 Ω} {U : ℝ → H Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)
local notation "μ" => volume.restrict Ω

theorem square_map (dom : Domain Ω Γ) :
    ∃ M : H1 Ω →L[ℝ] H1 Ω →L[ℝ] Scalar Ω,
      ∀ u, ⇑(M u u) =ᵐ[μ] fun x => ‖u.val 0 x‖ ^ 2 := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  obtain ⟨B,hB⟩ := DriftCompare.change_order (DriftCompare.value Ω) (q := 4)
    (fun u => (hC.velocity u).mem)
  let := four_pair
  let S : Vec →L[ℝ] Vec →L[ℝ] ℝ := innerSLFlip ℝ
  let M : H1 Ω →L[ℝ] H1 Ω →L[ℝ] Scalar Ω := (ContinuousLinearMap.precomp (Scalar Ω) B).comp ((S.holderL μ 4 4 2).comp B)
  refine ⟨M,fun u => ?_⟩
  filter_upwards [S.coeFn_holder (r := 2) (B u) (B u),hB u] with x he hb
  refine he.trans ?_
  rw [hb]
  exact real_inner_self_eq_norm_sq (u.val 0 x)

theorem speed_square (dom : Domain Ω Γ) (hu : MemLp u 2 τ)
    (hv : ∀ t ∈ Ioc 0 T, (u t).val 0 = U t) :
    ∃ W : ℝ → Scalar Ω, Integrable W τ ∧
      ∀ᵐ t ∂τ, ⇑(W t) =ᵐ[μ] fun x => ‖U t x‖^2 := by
  obtain ⟨M,hM⟩ := square_map dom
  refine ⟨fun t => M (u t) (u t),memLp_one_iff_integrable.mp (M.memLp_of_bilin 1 hu hu),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← hv t (Ioo_subset_Ioc_self ht)]
  exact hM _

def planeScalar (ho : IsOpen Ω) : H¹(region Ω) →L[ℝ] Scalar Ω :=
  let B : Lp ℝ 2 (volume.restrict (region Ω)) →ₗᵢ[ℝ] Scalar Ω :=
    Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv (coord_volume ho)
  B.toContinuousLinearMap.comp wkpBaseCoordinateCLM

theorem scalar_integral (ho : IsOpen Ω) (u : H¹(region Ω)) :
    (∫ x in Ω, planeScalar ho u x) = ∫ y in region Ω, wkpBaseCoordinateCLM u y :=
  (integral_congr_ae (Lp.coeFn_compMeasurePreserving (wkpBaseCoordinateCLM u)
    (coord_volume ho))).trans (coord_integral ho _)

end SingleControl.Pressure

