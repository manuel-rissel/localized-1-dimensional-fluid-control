module
public import SingleControl.HigherEulerPath

/-! A single compact support for the full two-time family, including
rough data and an almost everywhere support constraint on the source. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow

open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
variable {B : Set Plane}
theorem exterior (hb : MeasurableSet B) :
    ∃ L : Scalar Ω →L[ℝ] Lp ℝ 2 ((volume.restrict Ω).restrict Bᶜ),
      ∀ f : Scalar Ω, L f = 0 ↔ Supported B f := by
  have he : (volume.restrict Ω).restrict Bᶜ ≤ (1 : ENNReal) • volume.restrict Ω := by
    rw [one_smul]
    exact Measure.restrict_le_self
  refine ⟨Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top he,fun f => ?_⟩
  have hh := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top he f
  rw [Lp.eq_zero_iff_ae_eq_zero,show Supported B f ↔
    f =ᵐ[(volume.restrict Ω).restrict Bᶜ] (0 : Plane → ℝ) from
      (ae_restrict_iff' hb.compl).symm]
  exact ⟨fun h => hh.symm.trans h,fun h => hh.trans h⟩

include hv hy in
theorem correction_support (h : Energy.Path dom Y S) (hc : IsClosed B)
    (r : I) (hr : Supported B (Y.q r).1) (v : Scalar Ω) : Supported B (A.N.op r v) := by
  have hu := smooth_slice hv (r:ℝ)
  have hq := (Energy.velocity_hodge (h.admissible r r.property) hu (hy r r.property)).2
  have hz : planarCurl (V r) =ᵐ[volume.restrict (Ω \ B)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hq,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hr,
      ae_restrict_mem (dom.isOpen.sdiff hc).measurableSet] with x he ha hx
    exact he.symm.trans (ha hx.2)
  have ho := dom.isOpen.sdiff hc
  have he := Measure.eqOn_open_of_ae_eq hz ho
    (planarCurl_contDiff hu).continuous.continuousOn continuousOn_const
  filter_upwards [A.formula r v,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi hn
  have he' : planarCurl (V r) =ᶠ[𝓝 x] fun _ => 0 :=
    eventuallyEq_of_mem (ho.mem_nhds ⟨hi,hn⟩) he
  simp [hx,Spatial.gradient,he'.fderiv_eq]

def tube (B : Set Plane) (t : I) := (fun p : I × Plane => A.flow.Φ t p.1 p.2) '' (univ ×ˢ B)

theorem tube_compact (hc : IsCompact B) (hi : B ⊆ Ω) :
    IsCompact (⋃ t, tube A B t) ∧ (⋃ t, tube A B t) ⊆ Ω := by
  have he : (⋃ t, tube A B t) =
      (fun p : (I × I) × Plane => A.flow.Φ p.1.1 p.1.2 p.2) '' (univ ×ˢ B) := by
    ext x
    simp [tube,Set.mem_image]
  rw [he]
  exact ⟨(isCompact_univ.prod hc).image ((A.flow.joint.comp continuous_fst).eval continuous_snd),
    image_subset_iff.mpr fun p hp => A.inside _ _ (hi hp.2)⟩

theorem tube_closed (hc : IsCompact B) (t : I) : IsClosed (tube A B t) :=
  ((isCompact_univ.prod hc).image
    ((A.flow.joint.comp (continuous_const.prodMk continuous_fst)).eval continuous_snd)).isClosed

include hv hy in
theorem tube_support (h : Energy.Path dom Y S) (hc : IsCompact B)
    (hB : ∀ r : I, Supported B (Y.q r).1) (hx : Supported B x)
    (hg : IntegrableOn g (Icc 0 S)) (hs : ∀ᵐ r ∂volume.restrict (Icc 0 S), Supported B (g r))
    (hw : Distribution A Y x g s w) (t : I) : Supported (tube A B t) (w t) := by
  obtain ⟨L,hL⟩ := exterior (Ω := Ω) (tube_closed A hc t).measurableSet
  have ht (r : I) {v : Scalar Ω} (ha : Supported B v) : L (A.flow.transport.op t r v) = 0 := by
    apply (hL _).mpr
    filter_upwards [A.flow.formula t r v,(A.flow.area r t).quasiMeasurePreserving.ae ha]
      with x hx he hn
    refine hx.trans (he (fun hh => hn ?_))
    exact ⟨(r,A.flow.Φ r t x),⟨mem_univ _,hh⟩,by simp only [A.flow.compose,A.flow.identity]⟩
  have hm := (distribution_iff A hv hy (tangent_of_path hv hy h) hg).mp hw
  apply (hL _).mp
  rw [(mild_iff hg hw.1).mp hm t,map_add,ht s hx,zero_add,
    ← L.intervalIntegral_comp_comm
      (between_int (source_int A.flow.transport (net_int A.flow.transport A.N hg hw.1) t) s t)]
  refine (intervalIntegral.integral_congr_ae_restrict ?_).trans intervalIntegral.integral_zero
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) hs] with r hr
  let a := A.flow.transport.clip r
  apply ht a
  have hn := correction_support A hv hy h hc.isClosed a (hB a) (w a)
  filter_upwards [hr,hn,Lp.coeFn_sub (g r) (A.N.op a (w a))] with x hx he hd hx'
  exact hd.trans (by rw [Pi.sub_apply,hx hx',he hx',sub_zero])

end SingleControl.HigherEuler
