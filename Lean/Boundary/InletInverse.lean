module
public import Boundary.InletDomain

/-!
# The inverse passage map across the inlet

The entrance determinant remains nonzero on both sides of time zero.
Openness of the extended image and smoothness of the inverse follow
from the inverse function theorem. Its only wall points lie on the inlet.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

omit spatialPair in
private theorem open_entrance {F : Plane → Plane} {U : Set Plane} (ho : IsOpen U)
    (hs : ContDiffOn ℝ ∞ F U)
    (hj : ∀ x ∈ U, LinearMap.det (fderiv ℝ F x).toLinearMap ≠ 0) :
    IsOpen (F '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let e := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero (hj x hx)
  have h := hs.contDiffAt (ho.mem_nhds hx)
  have hd : HasFDerivAt F (e : Plane →L[ℝ] Plane) x := by
    rw [show (e : Plane →L[ℝ] Plane) = fderiv ℝ F x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  rw [← (h.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map (ho.mem_nhds hx)

theorem PotentialData.inlet_inverse (d : PotentialData c) :
    ∃ (V : Set Plane) (B : Plane → Plane), IsOpen V ∧ Ω ⊆ V ∧
      c.ξ '' Ioo 1 2 ⊆ V ∧ (∀ z ∈ frontier Ω, z ∈ V → z ∈ c.ξ '' Ioo 1 2) ∧
      ContDiffOn ℝ ∞ B V ∧
      ∀ r ∈ d.steady.region, B (Transit.entrance d.steady.Φ c.ξ r) = r := by
  obtain ⟨U,ho,hsub,hzero,hlabels,hi,hw⟩ := d.inlet_domain
  let F := Transit.entrance d.steady.Φ c.ξ
  let f := Classical.choice (Extension.exists_extension d.dom.bounded.closure d.stream d.smooth)
  have hs : ContDiffOn ℝ ∞ F U :=
    fun r hr => (d.regular f r (hlabels r hr)).contDiffWithinAt
  have hj (r : Plane) (hr : r ∈ U) :
      LinearMap.det (fderiv ℝ F r).toLinearMap ≠ 0 := by
    have hy := hlabels r hr
    have hn := GatePair.cut_mem hy
    exact abs_pos.mp ((mul_pos (lt_trans (by norm_num) hn.1)
      (GatePair.f_pos _ hy)).trans_eq (d.jacobian f r hy).symm)
  have hb : BijOn F U (F '' U) := ⟨mapsTo_image _ _,hi,surjOn_image _ _⟩
  obtain ⟨_,hbij,_⟩ := d.steady.coordinates d.dom.isOpen d.dom.bounded.isCompact_closure
    d.dom.nonempty
  refine ⟨F '' U,Function.invFunOn F U,open_entrance ho hs hj,
    hbij.surjOn.trans (image_mono hsub),?_,?_,Transit.smooth_inverse ho hb hs hj,
    fun _ hr => hi.leftInvOn_invFunOn (hsub hr)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨(0,y),hzero y hy,d.steady.identity _⟩
  · rintro _ hz ⟨r,hr,rfl⟩
    refine ⟨r.2,hlabels r hr,?_⟩
    unfold F Transit.entrance
    rw [hw r hr hz,d.steady.identity]

end LocalizedBoundary
