module

public import Planar.Linearised.WallBoundsSlice

/-! # Joint continuity of restricted spatial jets on the closed slab

Only the values of the chosen spatial extensions on the closure matter.
Uniqueness of the spatial derivative there identifies the derivative
of the extension with the spatial part of the joint derivative.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {S : ℝ}

include dom in
theorem slice_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : 0 < S) {f : ℝ → Plane → E} (hs : ∀ t, ContDiff ℝ ∞ (f t))
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (f p.1) p.2) (Icc 0 S ×ˢ closure Ω) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Plane
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω)) (Icc 0 S ×ˢ closure Ω) :=
    hf.fderivWithin ((uniqueDiffOn_Icc hS).prod (unique_wall dom)) (by simp)
  apply (hd.clm_comp (contDiffOn_const (c := L))).congr
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht' : HasFDerivWithinAt (fun y => (t,y)) L (closure Ω) x :=
    (hasFDerivWithinAt_const t x (closure Ω)).prodMk (hasFDerivWithinAt_id x (closure Ω))
  have he := (hf.differentiableOn (by simp) (t,x) ⟨ht,hx⟩).hasFDerivWithinAt.comp
    (f := fun y => (t,y)) x ht' (fun _ hy => ⟨ht,hy⟩)
  exact (unique_wall dom x hx).eq (((hs t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    he

include dom in
theorem spatial_tensor_on (j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : 0 < S) {f : ℝ → Plane → E} (hs : ∀ t, ContDiff ℝ ∞ (f t))
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => iteratedFDeriv ℝ j (f p.1) p.2) (Icc 0 S ×ˢ closure Ω) := by
  induction j generalizing E with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ Plane E).symm.contDiff.comp_contDiffOn hf
  | succ j ih =>
    have ht := ih (E := Plane →L[ℝ] E) (f := fun t => fderiv ℝ (f t))
      (fun t => (hs t).fderiv_right (by simp)) (slice_derivative dom hS hs hf)
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ j Plane E).symm.contDiff.comp_contDiffOn ht

theorem continuous_lift (hS : 0 < S) {u : ℝ → Smooth}
    (hu : ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ closure Ω)) (m : ℕ) :
    ContinuousOn (fun t => ofSmooth dom m (u t)) (Icc 0 S) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  let F := fun p : ℝ × Plane => iteratedFDeriv ℝ (j:ℕ) (u p.1).val p.2
  have hc : ContinuousOn F (Icc 0 S ×ˢ closure Ω) :=
    (spatial_tensor_on dom j hS (f := fun t => (u t).val) (fun t => smooth _) hu).continuousOn
  let B : C((Icc 0 S) × WallData.region dom, Plane [×(j:ℕ)]→L[ℝ] ℝ) :=
    ⟨fun p => F (p.1,p.2),hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property,p.2.property⟩)⟩
  exact (WallData.sample dom 2).continuous.comp B.curry.continuous

end Planar.Linearised.Wall.Sobolev
