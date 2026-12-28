module
public import SingleControl.HigherEulerDistribution

/-! Transported smooth tests on a common compact subset determine the solution. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Planar.Linearised Planar.Linearised.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped Topology Interval ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
open Planar.Interior Planar.Interior.Passage
variable {Y P : Motion Ω} {s t b : Time S} {x : Scalar Ω}
  {g : ℝ → Scalar Ω} {w : Time S → Scalar Ω}
  (hy : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t))

open Planar Planar.Interior.WallEvolution WallFlow SmoothFlow

include hv hy in
theorem samples_dense (ht : Tangent dom S V) (h : Distribution A Y x g s w) :
    ∀ u ∈ Icc 0 S, Dense {z : Scalar Ω | ∃ P : Motion Ω, Travels dom Y S P ∧
      Paired A Y x g s w P ∧ (P.q u).1 = z} := by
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
    filter_upwards [sample_dt dom hg hg' t, sample_advection dom hg hg' (hy t ha) t,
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
  refine ⟨P,hh,h.2 g hg hg' ?_,?_⟩
  · let F := fun p : ℝ × Plane => motionMap Z p.1 s p.2
    have hF : Continuous F :=
      ((flow_contDiff Z).continuous.comp
        ((continuous_fst.sub continuous_const).prodMk (continuous_const.prodMk continuous_snd))).snd
    have hc := (isCompact_Icc (a := (0:ℝ)) (b := S)).prod hq.2.1.isCompact
    refine ⟨F '' (Icc 0 S ×ˢ tsupport f),?_,hc.image hF,?_⟩
    · rintro _ ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
      exact stays_inside dom hv ht hz he hu hs (hq.2.2.1 hx)
    intro u hu
    refine closure_minimal ?_ (hc.image hF).isClosed
    intro x hx
    rw [(heq u hu).self_of_nhds] at hx
    exact ⟨(u,motionMap Z s u x),⟨hu,subset_tsupport f hx⟩,
      by simp only [F,motion_comp hz,motion_identity]⟩
  apply Lp.ext
  have hgs : g s = f := by
    rw [(heq s hs).self_of_nhds]
    exact funext fun x => congrArg f (motion_identity Z s x)
  have h := sample_ae dom hg hg' s
  rw [hgs] at h
  exact h.trans hq.2.2.2


include hv hy in
theorem distribution_iff (ht : Tangent dom S V) (hg : IntegrableOn g (Icc 0 S)) :
    Distribution A Y x g s w ↔ Mild A.flow.transport A.N x g s w := by
  refine ⟨?_,fun h => of_weak A (weak_of_mild A hv hy hg h)⟩
  intro h
  apply (mild_iff hg h.1).mpr
  intro t
  let y := A.flow.transport.op t s x +
    (∫ r in (s:ℝ)..(t:ℝ), source A.flow.transport (net A.flow.transport A.N g w) t r)
  have hh := samples_dense A hv hy ht h t t.property
  apply ext_inner_left ℝ
  apply fun z => closure_minimal (s := _) (t := {z : Scalar Ω | ⟪z,w t⟫_ℝ = ⟪z,y⟫_ℝ}) ?_
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (hh z)
  rintro _ ⟨P,hP,he,rfl⟩
  exact on_carrier A hv hy hg h.1 he hP t

end SingleControl.HigherEuler
