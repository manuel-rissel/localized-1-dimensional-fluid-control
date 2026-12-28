module

public import Planar.InletProof.GoodLabels

/-! # Smooth inversion on the regular part of the inlet -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable [pair : GatePair]

def label (p : Plane) : Plane := (p.1,GatePair.ratio p.2)

def patch (S : ℝ) : Set Plane := Ioo 0 S ×ˢ good

theorem patch_open (S : ℝ) : IsOpen (patch S) := isOpen_Ioo.prod good_open

theorem label_smooth (S : ℝ) : ContDiffOn ℝ ∞ label (patch S) :=
  contDiffOn_fst.prodMk (ratio_smooth.comp contDiffOn_snd (fun _ hp => hp.2.1.1))

theorem label_bij (S : ℝ) (h : Saturating) : BijOn label (patch S) (label '' patch S) := by
  refine ⟨mapsTo_image _ _,?_,surjOn_image _ _⟩
  intro p hp q hq he
  exact Prod.ext (by have e := congrArg Prod.fst he; exact e) (h.1 hp.2.1.1 hq.2.1.1 (congrArg Prod.snd he))

theorem label_det {S : ℝ} {p : Plane} (hp : p ∈ patch S) :
    LinearMap.det (fderiv ℝ label p).toLinearMap ≠ 0 := by
  have h := ((ratio_smooth.contDiffAt
    (isOpen_Ioo.mem_nhds hp.2.1.1)).differentiableAt (by simp)).hasDerivAt
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (h.comp_hasFDerivAt p hasFDerivAt_snd)
  have he : fderiv ℝ label p = _ := hd.fderiv
  rw [he,Transit.det_columns]
  simpa [Transit.area] using (show deriv GatePair.ratio p.2 ≠ 0 from hp.2.2)

theorem image_open (S : ℝ) : IsOpen (label '' patch S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  let e := (fderiv ℝ label p).toContinuousLinearEquivOfDetNeZero (label_det hp)
  have h := (label_smooth S).contDiffAt ((patch_open S).mem_nhds hp)
  have hd : HasFDerivAt label (e : Plane →L[ℝ] Plane) p := by
    rw [show (e : Plane →L[ℝ] Plane) = fderiv ℝ label p from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  rw [← (h.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map ((patch_open S).mem_nhds hp)

variable (c : Chart Ω Γ) (S : ℝ)

/-- Divide by the vorticity trace only on the good labels. The output,
as a function of the normal ratio, is set to zero outside this chart. -/
def convertLabels : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun f := (label '' patch S).indicator (fun p =>
    let u := Function.invFunOn label (patch S) p
    f u / inletCurl c u.2)
  map_add' f g := by
    ext p
    by_cases h : p ∈ label '' patch S <;> simp [h,add_div]
  map_smul' a f := by
    ext p
    by_cases h : p ∈ label '' patch S <;> simp [h,mul_div_assoc]

theorem converted (h : Saturating) (f : Plane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ patch S) :
    ContDiff ℝ ∞ (convertLabels c S f) ∧
      tsupport (convertLabels c S f) ⊆ Ioo 0 S ×ˢ Ioo 1 2 := by
  let D := patch S
  let I := label '' D
  let Z := Function.invFunOn label D
  have hb := label_bij S h
  have hi : ContDiffOn ℝ ∞ Z I :=
    Transit.smooth_inverse (patch_open S) hb (label_smooth S) (fun _ => label_det)
  have hk := IsCompact.image_of_continuousOn hc ((label_smooth S).continuousOn.mono hs)
  have hsub : Function.support (convertLabels c S f) ⊆ label '' tsupport f := by
    intro p hp
    have hp' : p ∈ I := by
      by_contra hn
      exact hp (indicator_of_notMem hn (fun q => f (Z q) / inletCurl c (Z q).2))
    refine ⟨Z p,subset_tsupport _ ?_,hb.surjOn.rightInvOn_invFunOn hp'⟩
    intro h0
    apply hp
    change I.indicator (fun q => f (Z q) / inletCurl c (Z q).2) p = 0
    rw [indicator_of_mem hp',h0,zero_div]
  have ht : tsupport (convertLabels c S f) ⊆ I :=
    (closure_minimal hsub hk.isClosed).trans (image_mono hs)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,ht.trans ?_⟩
  · intro p
    by_cases hp : p ∈ I
    · have hZ := hi.contDiffAt ((image_open S).mem_nhds hp)
      have hgood : Z p ∈ D := hb.surjOn.mapsTo_invFunOn hp
      have hn : inletCurl c (Z p).2 ≠ 0 := div_ne_zero hgood.2.1.2 c.L_pos.ne'
      have hx := (hf.contDiffAt.comp p hZ).div
        ((inletCurl_smooth c).contDiffAt.comp p hZ.snd) hn
      exact hx.congr_of_eventuallyEq (((image_open S).eventually_mem hp).mono
        (fun _ h' => indicator_of_mem h' (fun q => f (Z q) / inletCurl c (Z q).2)))
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun he => hp (ht he)))
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨hp.1,GatePair.ratio_mem _ hp.2.1.1⟩

theorem read_signal (h : Saturating) (f : Plane → ℝ)
    (hs : tsupport f ⊆ patch S) (t y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    inletCurl c y * convertLabels c S f (t,GatePair.ratio y) = f (t,y) := by
  let D := patch S
  let I := label '' D
  let Z := Function.invFunOn label D
  change inletCurl c y * I.indicator
    (fun u => f (Z u) / inletCurl c (Z u).2) (label (t,y)) = _
  by_cases hp : (t,y) ∈ D
  · rw [indicator_of_mem (mem_image_of_mem _ hp)]
    have he : Z (label (t,y)) = (t,y) := (label_bij S h).injOn.leftInvOn_invFunOn hp
    rw [he]
    exact mul_div_cancel₀ _ (show inletCurl c y ≠ 0 from div_ne_zero hp.2.1.2 c.L_pos.ne')
  · have hn : label (t,y) ∉ I := by
      rintro ⟨p,hp',he⟩
      exact hp ((show p = (t,y) from Prod.ext (by have e := congrArg Prod.fst he; exact e)
        (h.1 hp'.2.1.1 hy (congrArg Prod.snd he))) ▸ hp')
    have hz : f (t,y) = 0 := by_contra fun h' => hp (hs (subset_tsupport f h'))
    rw [indicator_of_notMem hn,mul_zero,hz]

end Planar.InletProof
