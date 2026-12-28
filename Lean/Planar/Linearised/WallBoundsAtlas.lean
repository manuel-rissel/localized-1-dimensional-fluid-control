module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBoundsWeak
public import Boundary.PoissonOrders

/-! # Plane tensors and the Euclidean Sobolev graph used for Poisson regularity -/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace
open FlowAnalysis.PlaneTensorCoordinates (exists_norm_sq_le_coordinate_sq_sum)
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

abbrev Graph (Ω : Set Plane) (m : ℕ) := WkpSpaceOn 2 m 2 (region Ω)

/-- Transfer a Cartesian representative to the graph space, without
imposing a trace condition on the scalar. -/
def Matches {m : ℕ} (v : Smooth) (U : Graph Ω m) :=
  baseRepresentative U =ᵐ[volume.restrict (region Ω)] (v.val ∘ vectorEquiv.symm)

include dom in
theorem graph_exists (m : ℕ) (v : Smooth) : ∃ U : Graph Ω m, Matches v U :=
  exists_HkSpaceOn_of_contDiff_of_isBounded (region_bounded dom.bounded) _
    (((smooth v).comp vectorEquiv.symm.contDiff).of_le (by simp))

theorem basis_axis (i : Fin 2) : Module.Basis.finTwoProd ℝ i = axis i := by
  fin_cases i <;> simp [axis]

private theorem row_identity (v : Smooth) (α : List (Fin 2)) (x : Plane) :
    PDE.iteratedPartialDeriv α (v.val ∘ vectorEquiv.symm) (vectorEquiv x) =
      iteratedFDeriv ℝ α.length v.val x (fun i => axis (α.get i)) := by
  induction α generalizing x with
  | nil => simp [PDE.iteratedPartialDeriv]
  | cons i β ih =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin β.length => Plane) ℝ
      (fun k => axis (β.get k))
    let f := L ∘ iteratedFDeriv ℝ β.length v.val
    have hm : ContDiff ℝ ∞ (iteratedFDeriv ℝ β.length v.val) :=
      (smooth v).iteratedFDeriv_right (by simp)
    have hf : ContDiff ℝ ∞ f := L.contDiff.comp hm
    have he : (fun y => PDE.iteratedPartialDeriv β (v.val ∘ vectorEquiv.symm) y) =
        f ∘ vectorEquiv.symm := by
      funext y
      have hy := ih (vectorEquiv.symm y)
      rw [vectorEquiv.apply_symm_apply] at hy
      exact hy
    change fderiv ℝ (fun y => PDE.iteratedPartialDeriv β (v.val ∘ vectorEquiv.symm) y)
      (vectorEquiv x) (unit i) = iteratedFDeriv ℝ (β.length+1) v.val x _
    rw [he,deriv_pull hf,iteratedFDeriv_succ_apply_left]
    have h := L.hasFDerivAt.comp x (hm.differentiable (by simp) x).hasFDerivAt
    unfold f
    rw [h.fderiv]
    rfl

include dom in
theorem coordinate_ae {m : ℕ} {v : Smooth} {U : Graph Ω m} (h : Matches v U)
    (α : List (Fin 2)) (hα : α.length ≤ m) :
    ∀ᵐ x ∂μΩ, U.val (derivIndexOfList α hα) (vectorEquiv x) =
      iteratedFDeriv ℝ α.length v.val x (fun i => axis (α.get i)) := by
  have hw := (U.property.hasWeakDerivativeOn_list α hα).congr_ae h .rfl
  have hu := hw.unique_ae (region_open dom.isOpen)
    (hasWeakDerivativeOn_iteratedPartialDeriv ((smooth v).comp vectorEquiv.symm.contDiff) α)
  filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hu]
    with x hx using hx.trans (row_identity v α x)

include dom in
theorem coordinate_norm {m : ℕ} {v : Smooth} {U : Graph Ω m} (h : Matches v U)
    (α : List (Fin 2)) (hα : α.length ≤ m) :
    ‖U.val (derivIndexOfList α hα)‖ ^ 2 =
      ∫ x in Ω, ‖iteratedFDeriv ℝ α.length v.val x (fun i => axis (α.get i))‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  change (∫ y in region Ω, ‖U.val (derivIndexOfList α hα) y‖ ^ 2) = _
  rw [← coord_integral dom.isOpen]
  apply integral_congr_ae
  filter_upwards [coordinate_ae dom h α hα] with x hx
  rw [hx]

end Planar.Linearised.Wall.Sobolev
