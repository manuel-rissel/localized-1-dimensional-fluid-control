module
public import SingleControl.ConeHeatAmbient

/-! # Classical passive solutions for homogeneous wall data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {M : Scalar Ω →L[ℝ] H Ω} {α : ℝ → ℝ} {Z : ℝ → Scalar Ω}

open SingleControl.Pulse.Cartesian (potentialMap potential_weak)
variable {Y : Plane → Plane}

open SingleControl.Pulse.Cartesian (laplace)

open SingleControl.Pulse.Cartesian (Flow)
variable {F : Flow}

structure Reduced (Ω : Set Plane) (T : ℝ) (Y : Plane → Plane)
    (α : ℝ → ℝ) (F u : Flow) : Prop where
  joint : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω)
  init : ∀ x ∈ closure Ω, u 0 x = 0
  wall : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, u t x = 0
  smooth : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (u t)
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun r => u r x)
    (laplace (u t) x - α t * fderiv ℝ (u t) x (Y x) - F t x) t

namespace SmoothPath
variable {P : Scalar Ω →L[ℝ] C(closure Ω,ℝ)}
    (p : SmoothPath T M α Z)

private theorem representatives (h : Domain Ω Γ) (a : Field M Y) (ha : ContDiff ℝ ∞ α)
    (hz : ∀ k, TimeOrder Ω T k Z)
    (hp : ∀ z, ext (P z) =ᵐ[volume.restrict Ω] ⇑(potentialMap h z)) :
    ∃ u : Flow, (∀ t, EqOn (u t) (ext (P (p.load t))) (closure Ω)) ∧
      ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (u t) ∧ ⇑(p.u t) =ᵐ[volume.restrict Ω] u t ∧
        ∀ x ∈ frontier Ω, u t x = 0 := by
  classical
  choose U V hu hv he he' hG hw using fun t ht => p.spatial h a ha hz (t := t) ht
  let u : Flow := fun t => if ht : t ∈ Ioo 0 T then U t ht else ext (P (p.load t))
  refine ⟨u,?_,?_⟩
  · intro s
    by_cases hs : s ∈ Ioo 0 T
    · rw [show u s = U s hs from dite_eq_left hs]
      apply eq_of_ae h (hu s hs).continuous.continuousOn (ext_cont _)
      refine (he s hs).symm.trans ?_
      rw [p.inverse h (Ioo_subset_Icc_self hs)]
      exact (hp _).symm
    · simp only [u,dite_eq_right hs]
      exact fun _ _ => rfl
  · intro s hs
    simp only [u,dite_eq_left hs]
    exact ⟨hu s hs,he s hs,hw s hs⟩

private theorem joint [CompactSpace (closure Ω)] (hα : Continuous α) (hZ : ContinuousOn Z (Icc 0 T)) {u : Flow}
    (he : ∀ t, EqOn (u t) (ext (P (p.load t))) (closure Ω)) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω) := by
  have hc : ContinuousOn p.load (Icc 0 T) :=
    ((p.flat_v 0).base.1.add (hα.continuousOn.smul
      (M.adjoint.continuous.comp_continuousOn (p.flat_G 0).base.1))).add hZ
  rw [continuousOn_iff_continuous_domRestrict]
  let X := ↥(Icc 0 T ×ˢ closure Ω)
  have ht : Continuous (fun z : X => P (p.load z.val.1)) :=
    P.continuous.comp (hc.comp_continuous continuous_subtype_val.fst (fun z => z.property.1))
  have hx : Continuous (fun z : X => (⟨z.val.2,z.property.2⟩ : closure Ω)) :=
    continuous_subtype_val.snd.subtype_mk _
  exact (ht.eval hx).congr fun z => ((he _ z.property.2).trans (ext_mem _ z.property.2)).symm

private theorem wall (hT : 0 < T) {u : Flow}
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω))
    (hw : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, u t x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, u t x = 0 := by
  intro t ht x hx
  have hh : ContinuousOn (fun s => u s x) (Icc 0 T) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,hx.1⟩)
  have hcl : t ∈ closure (Ioo 0 T) := (closure_Ioo hT.ne).symm ▸ ht
  have : NeBot (𝓝[Ioo 0 T] t) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique ((hh t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun s hs => (hw s hs x hx).symm))

private theorem point_derivative (h : Domain Ω Γ) (a : Field M Y)
    (ha : ContDiff ℝ ∞ α) (hz : ∀ k, TimeOrder Ω T k Z)
    (hp : ∀ z, ext (P z) =ᵐ[volume.restrict Ω] ⇑(potentialMap h z))
    {u : Flow} (he : ∀ t, EqOn (u t) (ext (P (p.load t))) (closure Ω))
    (ht : t ∈ Ioo 0 T) {x : Plane} (hx : x ∈ Ω) :
    ∃ v : Plane → ℝ, Continuous v ∧ ⇑(p.v t) =ᵐ[volume.restrict Ω] v ∧
      HasDerivAt (fun r => u r x) (v x) t := by
  obtain ⟨_,v,_,hv,_,he',_,_⟩ := p.spatial h a ha hz ht
  refine ⟨v,hv.continuous,he',?_⟩
  have hx' := subset_closure hx
  let ev := (ContinuousMap.evalCLM ℝ (⟨x,hx'⟩ : closure Ω)).comp P
  have hv' : v x = ev (deriv p.load t) := by
    refine Eq.trans (eq_of_ae h hv.continuous.continuousOn
      (ext_cont (P (deriv p.load t))) ?_ hx') (ext_mem _ hx')
    refine he'.symm.trans ?_
    rw [p.inverse_time h ha (hz 0).smooth ht]
    exact (hp _).symm
  have hd := ((p.load_smooth ha (hz 0).smooth).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  rw [hv']
  exact (ev.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (he s hx').trans (ext_mem _ hx'))

theorem physical (h : Domain Ω Γ) (hT : 0 < T) (a : Field M Y)
    (ha : ContDiff ℝ ∞ α) (hz : ∀ k, TimeOrder Ω T k Z) (hh : ∀ n, Flat T n Z)
    (hf : ∀ t ∈ Ioo 0 T, Continuous (F t) ∧ ⇑(Z t) =ᵐ[volume.restrict Ω] F t) :
    ∃ u : Flow, Reduced Ω T Y α F u ∧
      ∀ t ∈ Icc 0 T, ⇑(p.u t) =ᵐ[volume.restrict Ω] u t := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp h.bounded.isCompact_closure
  obtain ⟨P,hp⟩ := observation h
  obtain ⟨u,he,hu⟩ := p.representatives h a ha hz hp
  have hc := p.joint ha.continuous (hh 0).base.1 he
  have hw := wall hT hc (fun s hs => (hu s hs).2.2)
  have hz₀ : p.load 0 = 0 := by
    change p.v 0 + α 0 • M.adjoint (p.G 0) + Z 0 = 0
    rw [(p.flat_v 0).base.2,(p.flat_G 0).base.2,(hh 0).base.2,map_zero,smul_zero,zero_add,add_zero]
  refine ⟨u,⟨hc,?_,hw,fun t ht => (hu t ht).1,?_⟩,?_⟩
  · intro x hx
    rw [he 0 hx,hz₀,map_zero,ext_mem _ hx]
    rfl
  · intro t ht x hx
    obtain ⟨v,hv,hv',hd⟩ := p.point_derivative h a ha hz hp he ht hx
    exact hd.congr_deriv (p.equation h a ht (hu t ht).1 hv (hf t ht).1
      (hu t ht).2.1 hv' (hf t ht).2 hx)
  · intro t ht
    rw [p.inverse h ht]
    exact (hp _).symm.trans ((ae_restrict_mem h.isOpen.measurableSet).mono
      fun _ hh => (he t (subset_closure hh)).symm)

end SmoothPath
end SingleControl.Cone.Passive
