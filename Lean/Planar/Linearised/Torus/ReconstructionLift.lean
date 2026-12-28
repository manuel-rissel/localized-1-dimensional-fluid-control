module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Clock
public import FlowAnalysis.FlowSobolevGenerator

/-! # From joint smoothness on the slab to smooth Sobolev-valued paths

A smooth clock maps all auxiliary times to the closed interval. Spatial
Sobolev realization can therefore be differentiated by the global
smooth-family theorem. Returning by the primitive identity retains the
one-sided derivatives, with no smooth extension hypothesis.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth periodic ambient)
open GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open CoreTransportSobolev (planarSobolev planarSobolev_congr planarSobolev_smul)
open scoped ContDiff
set_option maxHeartbeats 550000

variable {S : ℝ} (hS : 0 ≤ S) (F : ℝ → Plane → Plane)
  (hf : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 S ×ˢ univ))
  (D : Time S → SmoothField) (hD : ∀ t : Time S, (D t).val = F t)

private def auxTime (hS : 0 ≤ S) (r : ℝ) : Time S := ⟨Clock.σ S r, Clock.mem hS r⟩

include hf hD in
private theorem aux_smooth :
    ContDiff ℝ ∞ (Function.uncurry (fun r => (D (auxTime hS r)).val)) := by
  simp_rw [hD]
  exact contDiffOn_univ.mp (hf.comp
    (((Clock.smooth S).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun p _ => ⟨Clock.mem hS p.1, mem_univ _⟩))

include hf hD in
private theorem lift_continuous (m : ℕ) :
    Continuous (fun t : ℝ => ofSmooth m (D (projIcc 0 S hS t))) := by
  have ha : Continuous (fun r => ofSmooth m (D (auxTime hS r))) := by
    apply Continuous.subtype_mk
    exact SmoothSobolevFamily.continuous_planarSobolev m (fun r => (D (auxTime hS r)).val)
      (aux_smooth hS F hf D hD) (fun r => periodic _)
  have hc := ha.comp ((Clock.continuous_inv S).comp
    (continuous_subtype_val.comp (continuous_projIcc (h := hS))))
  refine hc.congr fun t => ?_
  have he : auxTime hS (Clock.inv S (projIcc 0 S hS t)) = projIcc 0 S hS t :=
    Subtype.ext (Clock.right_inv (projIcc 0 S hS t).property)
  simp only [Function.comp_apply, he]

include hf hD in
private theorem partial_exists (hs : 0 < S) :
    ∃ G : ℝ → Plane → Plane, ContDiffOn ℝ ∞ (Function.uncurry G) (Icc 0 S ×ˢ univ) ∧
      (∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => F r x) (G t x) (Icc 0 S) t) ∧
      ∃ E : Time S → SmoothField, ∀ t : Time S, (E t).val = G t := by
  let G := fun t x =>
    fderivWithin ℝ (Function.uncurry F) (Icc 0 S ×ˢ univ) (t,x) (1,0)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc 0 S ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ Plane ((1,0) : ℝ × Plane)).contDiff.comp_contDiffOn
      (hf.fderivWithin ((uniqueDiffOn_Icc hs).prod uniqueDiffOn_univ) (by simp))
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) (x : Plane) :
      HasDerivWithinAt (fun r => F r x) (G t x) (Icc 0 S) t :=
    (hf.differentiableOn (by simp) (t,x) ⟨ht,mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun r => (r,x)) t
      (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
      (show MapsTo (fun r => (r,x)) (Icc 0 S) (Icc 0 S ×ˢ univ) from fun r hr => ⟨hr,mem_univ _⟩)
  have hp (t : Time S) (x : Plane) (n) : G t (x + Periodization.shift 1 n) = G t x := by
    have he (r : ℝ) (hr : r ∈ Icc 0 S) : F r (x + Periodization.shift 1 n) = F r x := by
      change F (⟨r,hr⟩ : Time S) _ = F (⟨r,hr⟩ : Time S) _
      rw [← hD]
      exact periodic _ _ _
    exact (uniqueDiffOn_Icc hs t t.property).eq_deriv _ (hd t t.property _)
      ((hd t t.property x).congr he (he t t.property))
  have hsl (t : Time S) : ContDiff ℝ ∞ (G t) := contDiffOn_univ.mp
    (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property, mem_univ _⟩))
  exact ⟨G, hg, hd, fun t => ⟨G t, hsl t, hp t⟩, fun _ => rfl⟩

include hf hD in
private theorem lift_derivative (m : ℕ)
    (G : ℝ → Plane → Plane) (hg : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc 0 S ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => F r x) (G t x) (Icc 0 S) t)
    (E : Time S → SmoothField) (hE : ∀ t : Time S, (E t).val = G t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => ofSmooth m (D (projIcc 0 S hS r)))
      (ofSmooth m (E (projIcc 0 S hS t))) (Icc 0 S) t := by
  let B := fun r => (D (auxTime hS r)).val
  have hb := aux_smooth hS F hf D hD
  let z := fun r => ofSmooth m (D (auxTime hS r))
  let W := fun r (_ : Space m) => ofSmooth m (E (projIcc 0 S hS r))
  have hc : ContinuousOn (Function.uncurry W) (Icc 0 S ×ˢ univ) :=
    ((lift_continuous hS G hg E hE m).comp continuous_fst).continuousOn
  have hz (r : ℝ) : HasDerivAt z (deriv (Clock.σ S) r • W (Clock.σ S r) (z r)) r := by
    have hi : timeDerivative B r = fun x =>
        deriv (Clock.σ S) r • (E (projIcc 0 S hS (Clock.σ S r))).val x := by
      funext x
      apply (hasDerivAt_timeDerivative B hb r x).unique
      simp only [B, hD, hE, auxTime, projIcc_of_mem hS (Clock.mem hS r)]
      exact (hd _ (Clock.mem hS r) x).scomp_hasDerivAt r
        (((Clock.smooth S).differentiable (by simp) r).hasDerivAt) (Clock.mem hS)
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    rw [(ambient m).map_smul, show W (Clock.σ S r) (z r) =
      ofSmooth m (E (projIcc 0 S hS (Clock.σ S r))) by rfl,
      RealSmoothSobolev.ambient_ofSmooth, RealSmoothSobolev.realize_apply, ← planarSobolev_smul]
    convert SmoothSobolevFamily.hasDerivAt_planarSobolev m B hb (fun r => periodic _) r using 1
    · rfl
    exact planarSobolev_congr m _ _ _ _ _ _ hi.symm
  have he (r : ℝ) (hr : r ∈ Icc 0 S) :
      ofSmooth m (D (projIcc 0 S hS r)) = z (Clock.inv S r) := by
    rw [projIcc_of_mem hS hr]
    exact congrArg (fun a => ofSmooth m (D a))
      (Subtype.ext (Clock.right_inv hr).symm)
  exact (Clock.transfer hc hz ht).congr he (he t ht)

include hf hD in
theorem lift_joint (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r => ofSmooth m (D (projIcc 0 S hS r))) (Icc 0 S) := by
  rcases hS.eq_or_lt with hs | hs
  · apply (contDiffOn_const (c := ofSmooth m (D (projIcc 0 S hS 0)))).congr
    intro t ht
    rw [show t = 0 from le_antisymm (ht.2.trans hs.ge) ht.1]
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F D with
  | zero => exact (show ContDiffOn ℝ 0 _ _ from
      contDiffOn_zero.mpr (lift_continuous hS F hf D hD m).continuousOn)
  | succ n ih =>
    obtain ⟨G, hg, hd, E, hE⟩ := partial_exists F hf D hD hs
    have hd' := lift_derivative hS F hf D hD m G hg hd E hE
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hs)]
    exact ⟨fun t ht => (hd' t ht).differentiableWithinAt, by simp,
      (ih G hg E hE).congr (fun t ht => (hd' t ht).derivWithin (uniqueDiffOn_Icc hs t ht))⟩

end Planar.Linearised.Periodic
