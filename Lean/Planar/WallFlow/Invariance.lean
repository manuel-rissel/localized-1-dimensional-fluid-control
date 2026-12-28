module

public import Planar.WallFlow.Projection

/-! # The evolution of a smooth tangent velocity preserves the domain -/

@[expose] public noncomputable section
namespace Planar.Interior.WallFlow
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open SmoothFlow Passage
variable {Z W : VectorField (ℝ × Plane)} {S : ℝ} {V : ℝ → Plane → Plane}

theorem smooth_map (Z : VectorField (ℝ × Plane)) (s : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (motionMap Z s)) :=
  ((flow_contDiff Z).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_id)).snd

theorem wall_invariant (dom : Domain Ω Γ) {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hr : ∀ x, x ∈ Ω ↔ ρ x < 0)
    (hd : ∀ p : ℝ × Plane, fderiv ℝ ρ p.2 (W.value p).2 = 0)
    {x : Plane} (hx : x ∈ frontier Ω) (s t : ℝ) :
    motionMap W s t x ∈ frontier Ω := by
  have he (x : Plane) : ρ (motionMap W s t x) = ρ x := by
    let f := fun a => ρ (flow W a (t,x)).2
    have h (a : ℝ) : HasDerivAt f 0 a := by
      have hu := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt a
        (flow_hasDerivAt W a (t,x))
      exact (hd (flow W a (t,x))) ▸
        ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hu)
    have hh := is_const_of_deriv_eq_zero (fun a => (h a).differentiableAt)
      (fun a => (h a).deriv) (s-t) 0
    simpa only [f,flow_zero,motionMap] using hh
  have hc := (smooth_slice (smooth_map W s) t).continuous
  refine ⟨closure_minimal (t := motionMap W s t ⁻¹' closure Ω)
    (s := Ω) ?_ (isClosed_closure.preimage hc) hx.1,?_⟩
  · intro u hu
    exact subset_closure ((hr _).mpr ((he u).trans_lt ((hr _).mp hu)))
  · intro hu
    exact hx.2 (dom.isOpen.interior_eq.symm ▸
      (hr _).mpr ((he x).symm.trans_lt ((hr _).mp (interior_subset hu))))

theorem agree_wall (dom : Domain Ω Γ) (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ht : Tangent dom S V) (hz : ∀ p, (Z.value p).1 = 1)
    (he : ∀ t ∈ Icc 0 S, ∀ x ∈ closure Ω, (Z.value (t,x)).2 = V t x)
    {x : Plane} (hx : x ∈ frontier Ω) {s t : ℝ} (hs : s ∈ Icc 0 S) (hu : t ∈ Icc 0 S) :
    motionMap Z s t x ∈ frontier Ω := by
  obtain ⟨W,ρ,hw,hv',hρ,hr,hd⟩ := wall_field dom hv ht
  let f := fun a => flow Z (a-t) (t,x)
  let g := fun a => flow W (a-t) (t,x)
  have h0 : f t = g t := by simp [f,g,flow_zero]
  have df (a : ℝ) : HasDerivAt f (Z.value (f a)) a :=
    (flow_hasDerivAt Z (a-t) _).comp_sub_const a t
  have dg (a : ℝ) : HasDerivAt g (W.value (g a)) a :=
    (flow_hasDerivAt W (a-t) _).comp_sub_const a t
  have dg' (a : ℝ) (ha : a ∈ Icc 0 S) : HasDerivAt g (Z.value (g a)) a := by
    have hy := wall_invariant dom hρ hr hd hx a t
    have eq : W.value (g a) = Z.value (g a) := by
      apply Prod.ext
      · rw [hw,hz]
      · dsimp only [g]
        rw [motion_time hw,hv' a ha _ hy,he a ha _ hy.1]
    rw [← eq]
    exact dg a
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun a => (df a).continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun a => (dg a).continuousAt
  have hfg : f s = g s := by
    rcases le_total t s with h|h
    · exact ODE_solution_unique_of_mem_Icc_right
        (v := fun _ => Z.value) (s := fun _ => Set.univ) (a := t) (b := S)
        (fun _ _ => Z.value_lipschitz.lipschitzOnWith)
        hf.continuousOn (fun a _ => (df a).hasDerivWithinAt) (fun _ _ => mem_univ _)
        hg.continuousOn (fun a ha => (dg' a ⟨hu.1.trans ha.1,ha.2.le⟩).hasDerivWithinAt)
        (fun _ _ => mem_univ _) h0 ⟨h,hs.2⟩
    · exact ODE_solution_unique_of_mem_Icc_left
        (v := fun _ => Z.value) (s := fun _ => Set.univ) (a := 0) (b := t)
        (fun _ _ => Z.value_lipschitz.lipschitzOnWith)
        hf.continuousOn (fun a _ => (df a).hasDerivWithinAt) (fun _ _ => mem_univ _)
        hg.continuousOn (fun a ha => (dg' a ⟨ha.1.le,ha.2.trans hu.2⟩).hasDerivWithinAt)
        (fun _ _ => mem_univ _) h0 ⟨hs.1,h⟩
  change (f s).2 ∈ frontier Ω
  rw [hfg]
  exact wall_invariant dom hρ hr hd hx s t

theorem stays_inside (dom : Domain Ω Γ) (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ht : Tangent dom S V) (hz : ∀ p, (Z.value p).1 = 1)
    (he : ∀ t ∈ Icc 0 S, ∀ x ∈ closure Ω, (Z.value (t,x)).2 = V t x)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (hu : t ∈ Icc 0 S) : MapsTo (motionMap Z s t) Ω Ω := by
  intro x hx
  let f := fun a => motionMap Z a t x
  have hc : Continuous f := by
    exact ((flow_contDiff Z).continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).snd
  have hi : f t = x := motion_identity Z t x
  have connected := (isPreconnected_Icc (a := (0:ℝ)) (b := S)).image f hc.continuousOn
  apply connected.subset_of_closure_inter_subset dom.isOpen ⟨x,⟨t,hu,hi⟩,hx⟩ _ (mem_image_of_mem f hs)
  rintro _ ⟨hy,⟨a,ha,rfl⟩⟩
  by_contra hn
  have hy' : f a ∈ frontier Ω := ⟨hy,fun hi' => hn (interior_subset hi')⟩
  have hw := agree_wall dom hv ht hz he hy' hu ha
  rw [show motionMap Z t a (f a) = x from
    (motion_comp hz t a t x).trans (motion_identity Z t x)] at hw
  exact hw.2 (dom.isOpen.interior_eq.symm ▸ hx)

end Planar.Interior.WallFlow
