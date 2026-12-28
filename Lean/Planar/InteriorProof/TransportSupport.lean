module

public import Planar.InteriorProof.TransportTests

/-! # Propagation of compact vorticity support in the moving frame -/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω : Set Plane} {ψ : Plane → ℝ}

/-- Multiplication by the indicator of the exterior. Its kernel is the
space of vorticities vanishing almost everywhere outside the given set. -/
private theorem cutoff {B : Set Plane} (hb : MeasurableSet B) :
    ∃ L : Scalar Ω →L[ℝ] Scalar Ω, ∀ f : Scalar Ω,
      L f = 0 ↔ ∀ᵐ x ∂volume.restrict Ω, x ∉ B → f x = 0 := by
  let F (f : Scalar Ω) := ((Lp.memLp f).indicator hb.compl).toLp _
  have hf (f : Scalar Ω) : ⇑(F f) =ᵐ[volume.restrict Ω] Bᶜ.indicator f :=
    ((Lp.memLp f).indicator hb.compl).coeFn_toLp
  let M : Scalar Ω →ₗ[ℝ] Scalar Ω := {
    toFun := F
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hf (f+g),Lp.coeFn_add f g,Lp.coeFn_add (F f) (F g),hf f,hf g]
        with x hx ha hb' hf' hg'
      rw [hx,hb',Pi.add_apply,hf',hg']
      by_cases h : x ∈ Bᶜ
      · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,ha,Pi.add_apply]
      · rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,zero_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hf (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (F f),hf f]
        with x hx ha hb' hf'
      by_cases h : x ∈ Bᶜ <;> simp [hx,hb',hf',h,ha] }
  have hn (f : Scalar Ω) : ‖M f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    change ∀ᵐ x ∂volume.restrict Ω, ‖F f x‖ ≤ ‖f x‖
    filter_upwards [hf f] with x hx
    by_cases h : x ∈ Bᶜ <;> simp [hx,h]
  refine ⟨M.mkContinuous 1 hn,fun f => ?_⟩
  change F f = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h,hf f] with x hx he hx'
    exact (indicator_of_mem (show x ∈ Bᶜ from hx') f).symm.trans (he.symm.trans hx)
  · intro h
    filter_upwards [h,hf f] with x hx he
    by_cases hh : x ∈ Bᶜ
    · exact he.trans ((indicator_of_mem hh f).trans (hx hh))
    · exact he.trans (indicator_of_notMem hh _)

theorem Pull.support (p : Pull Ω ψ) (t : ℝ) {f : Scalar Ω} {B : Set Plane}
    (hf : ∀ᵐ x ∂volume.restrict Ω, x ∉ B → f x = 0) :
    ∀ᵐ x ∂volume.restrict Ω, x ∉ p.g.Φ (-t) '' B → p.P t f x = 0 := by
  filter_upwards [p.formula t f,(p.measure t).quasiMeasurePreserving.ae hf] with x hx he hn
  exact hx.trans (he (fun h => hn ⟨_,h,p.inverse t x⟩))

/-- Over a finite time interval all sources in the moving frame are
supported in one compact sweep of the source support. The exterior
projection has zero derivative, so it keeps its initial value. -/
theorem compact_curl {Ω : Set Plane} {ψ : Plane → ℝ}
    (p : Pull Ω ψ) (C : Scalar Ω →L[ℝ] Scalar Ω) {K : Set Plane} (hk : IsCompact K)
    (hs : K ⊆ Ω) (hC : ∀ f, ∀ᵐ x ∂volume.restrict Ω, x ∉ K → C f x = 0)
    (U : ℝ → Scalar Ω →L[ℝ] Scalar Ω) (h0 : ∀ f, U 0 f = f)
    (hd : ∀ f t, HasDerivAt (fun r => p.P (-r) (U r f)) (p.P (-t) (C (U t f))) t)
    {f : Scalar Ω} (hf : f ∈ TestSpace Ω) (t : ℝ) :
    ∃ B : Set Plane, IsCompact B ∧ B ⊆ Ω ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ B → U t f x = 0 := by
  obtain ⟨v,hv⟩ := hf
  let I := Icc (min 0 t) (max 0 t)
  let Φ (z : ℝ × Plane) := p.g.Φ z.1 z.2
  let B := tsupport v ∪ Φ '' (I ×ˢ K)
  have hb : IsCompact B := hv.2.1.isCompact.union
    ((isCompact_Icc.prod hk).image p.g.joint.continuous)
  have hsub : B ⊆ Ω := by
    refine union_subset hv.2.2.1 ?_
    rintro _ ⟨⟨r,x⟩,h,rfl⟩
    exact p.maps r (hs h.2)
  obtain ⟨L,hL⟩ := cutoff (Ω := Ω) hb.measurableSet
  let W (r : ℝ) := p.P (-r) (U r f)
  have hw : L (W 0) = 0 := by
    simp only [W,neg_zero,h0,p.zero]
    apply (hL f).mpr
    filter_upwards [hv.2.2.2] with x hx hx'
    exact hx.symm.trans (image_eq_zero_of_notMem_tsupport (fun h => hx' (Or.inl h)))
  have hder (r : ℝ) (hr : r ∈ I) : HasDerivAt (fun s => L (W s)) 0 r := by
    have hl : L (p.P (-r) (C (U r f))) = 0 := by
      apply (hL _).mpr
      have h := p.support (-r) (hC (U r f))
      rw [neg_neg] at h
      filter_upwards [h] with x hx hn
      refine hx (fun hmem => hn (Or.inr ?_))
      obtain ⟨y,hy,rfl⟩ := hmem
      exact ⟨(r,y),⟨hr,hy⟩,rfl⟩
    exact hl ▸ (L.hasFDerivAt.comp_hasDerivAt r (hd f r))
  have hc : ContinuousOn (fun r => L (W r)) I :=
    fun r hr => (hder r hr).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc (fun r hr =>
    (hder r (mem_Icc_of_Ico hr)).hasDerivWithinAt)
  have ht : L (W t) = 0 :=
    (hconst t ⟨min_le_right _ _,le_max_right _ _⟩).trans
      ((hconst 0 ⟨min_le_left _ _,le_max_left _ _⟩).symm.trans hw)
  refine ⟨p.g.Φ (-t) '' B,hb.image (p.space_smooth _).continuous,
    image_subset_iff.mpr (fun _ hx => p.maps _ (hsub hx)),?_⟩
  have hfin := p.support t ((hL _).mp ht)
  simpa only [W,← p.add,add_neg_cancel,p.zero] using hfin

end Planar.Interior.Transport
