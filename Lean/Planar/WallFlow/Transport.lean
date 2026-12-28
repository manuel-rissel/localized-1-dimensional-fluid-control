module

public import Planar.WallFlow.Invariance

/-! # Density of the transported tests for a smooth tangent velocity -/

@[expose] public noncomputable section
namespace Planar.Interior.WallFlow
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open SmoothFlow Passage
variable {Z : VectorField (ℝ × Plane)} {V : ℝ → Plane → Plane}
    {dom : Domain Ω Γ} {S : ℝ} {Y : Motion Ω}

theorem packet (dom : Domain Ω Γ)
    (hz : ∀ p, (Z.value p).1 = 1) (hi : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      MapsTo (motionMap Z s t) Ω Ω)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    {s : ℝ} (ht : s ∈ Icc 0 S) :
    ∃ g : ℝ → Plane → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ t, tsupport (g t) ⊆ Ω) ∧ ∀ t ∈ Icc 0 S,
        ∀ᶠ u in 𝓝 t, g u = f ∘ motionMap Z s u := by
  let F := fun p : ℝ × Plane => motionMap Z p.1 s p.2
  have hF : Continuous F :=
    ((flow_contDiff Z).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_const.prodMk continuous_snd))).snd
  have hsub : Icc 0 S ×ˢ tsupport f ⊆ F ⁻¹' Ω :=
    fun p hp => hi p.1 hp.1 s ht (hs hp.2)
  obtain ⟨U,V,hu,_,hI,hV,h⟩ :=
    generalized_tube_lemma isCompact_Icc hc.isCompact (dom.isOpen.preimage hF) hsub
  obtain ⟨W,hw,hiw,hwc,_⟩ := exists_open_between_and_isCompact_closure isCompact_Icc hu hI
  obtain ⟨χ,hχ,_,hχU,hχW⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hu isClosed_closure hwc
  let g (t : ℝ) (x : Plane) := χ t * f (motionMap Z s t x)
  refine ⟨g,(hχ.comp contDiff_fst).mul (hf.comp (smooth_map Z s)),?_,?_⟩
  · intro t
    by_cases ha : χ t = 0
    · simp [g,ha]
    have htu : t ∈ U := hχU ▸ (show t ∈ Function.support χ from ha)
    have hc' := hc.isCompact.image (smooth_slice (smooth_map Z t) s).continuous
    refine (closure_minimal ?_ hc'.isClosed).trans (image_subset_iff.mpr
      (fun x hx => h (show (t,x) ∈ U ×ˢ V from ⟨htu,hV hx⟩)))
    intro x hx
    have hne : f (motionMap Z s t x) ≠ 0 := fun he => hx (by simp [g,he])
    exact ⟨_,subset_tsupport f hne,by rw [motion_comp hz,motion_identity]⟩
  · intro t hts
    filter_upwards [hw.mem_nhds (hiw hts)] with u hu'
    funext x
    simp [g,(hχW u).mp (subset_closure hu')]

theorem rich (dom : Domain Ω Γ) (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ht : Tangent dom S V)
    (hvel : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) : Rich dom Y S := by
  obtain ⟨Z,hz,he,_⟩ := suspend dom S hv
  intro s hs
  apply Dense.mono _ (testSpace_dense dom.isOpen)
  rintro _ ⟨q,rfl⟩
  let f := representative Ω q
  have hq := representative_represents q
  obtain ⟨g,hg,hg',heq⟩ := packet dom hz
    (fun _ hu _ hw => stays_inside dom hv ht hz he hu hw) hq.1 hq.2.1 hq.2.2.1 hs
  let P := sample dom hg hg'
  have hh : Travels dom Y S P := by
    intro t ha
    refine ⟨sample_valid dom hg hg' t,?_⟩
    apply Lp.ext
    filter_upwards [sample_dt dom hg hg' t, sample_advection dom hg hg' (hvel t ha) t,
      Lp.coeFn_neg ((P.q t).2.2.1 (Y.q t).1),ae_restrict_mem dom.isOpen.measurableSet]
      with x hd hb hn hx
    have ht' : HasDerivAt (fun u => motionMap Z u t x) (V t x) t := by
      rw [← he t ha x (subset_closure hx)]
      exact motion_tangent
    have hu := (hasDerivAt_id' t).prodMk ht'
    have hd' := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hu
    change HasDerivAt (fun u : ℝ => g u (motionMap Z u t x))
      (fderiv ℝ (Function.uncurry g) (t,motionMap Z t t x) (1,V t x)) t at hd'
    rw [motion_identity] at hd'
    have hc : HasDerivAt (fun u : ℝ => g u (motionMap Z u t x)) 0 t := by
      apply (hasDerivAt_const t (f (motionMap Z s t x))).congr_of_eventuallyEq
      filter_upwards [heq t ha] with u h
      rw [h,Function.comp_apply,motion_comp hz]
    have hr := hd'.unique hc
    rw [split_derivative hg] at hr
    rw [hn,Pi.neg_apply]
    exact hd.trans ((eq_neg_of_add_eq_zero_left hr).trans (congrArg Neg.neg hb.symm))
  refine ⟨⟨P,hh⟩,?_⟩
  apply Lp.ext
  have hgs : g s = f := by
    rw [(heq s hs).self_of_nhds]
    exact funext fun x => congrArg f (motion_identity Z s x)
  have h := sample_ae dom hg hg' s
  rw [hgs] at h
  exact h.trans hq.2.2.2

end Planar.Interior.WallFlow
