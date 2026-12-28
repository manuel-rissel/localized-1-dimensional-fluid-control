module
public import SingleControl.WavePacketOffset
public import SingleControl.WavePacketShift
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue

/-! # The common Lie polynomial on the enlarged state space

The first component consists of weight, level and depth shift. The vector field
has zero first component. Consequently only derivatives in the position variables
enter the bracket, even for coefficients varying with the level.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Set
open scoped ContDiff

variable {U : Set ℝ}

def lift (P : Term U) : VF := translated (fun b => P.evalField b.1 b.2)

def elementary (U : Set ℝ) : Set VF :=
  {X | ∃ (n : ℤ) (hn : n ≠ 0) (sine : Bool) (a : Slow U), X = lift (.leaf n hn sine a)}

theorem lift_zero (U : Set ℝ) : lift (Term.zero (U := U)) = 0 := by
  funext y
  apply Prod.ext <;> simp [lift, translated, Term.evalField]

theorem lift_add (P Q : Term U) : lift (.add P Q) = lift P + lift Q := by
  funext y
  by_cases h : y.1.2 = 0 <;> apply Prod.ext <;> simp [lift, translated, Term.evalField,h]

theorem lift_scale (a : ℝ) (P : Term U) : lift (.scale a P) = a • lift P := by
  funext y
  by_cases h : y.1.2 = 0 <;> apply Prod.ext <;> simp [lift, translated, Term.evalField,h]

/-- Differentiation along a fibre sees a fixed translation or the zero
field. There is no differentiation of a logarithm at the added point. -/
theorem lift_vertical {P : Term U} (h : ContDiff ℝ ∞ (lift P)) (y : E) (v : ℝ × ℝ) :
    fderiv ℝ (lift P) y (0,v) = (0, if y.1.2 = 0 then 0 else
      fderiv ℝ (P.evalField y.1.1.1 y.1.1.2) (y.2 + offset y.1.2) v) := by
  have hd := (h.differentiable (by simp) y).hasFDerivAt
  have hv := (hasFDerivAt_const y.1 y.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2)
  have h₁ := hd.comp y.2 hv
  change HasFDerivAt (lift P ∘ (fun x : ℝ × ℝ => (y.1,x))) _ y.2 at h₁
  by_cases hq : y.1.2 = 0
  · have e : lift P ∘ (fun x : ℝ × ℝ => (y.1,x)) = fun _ => (0 : E) := by
      funext x
      simp [lift,translated,hq]
    rw [ite_eq_left hq]
    have h₂ := hasFDerivAt_const (0 : E) y.2 (𝕜 := ℝ)
    rw [e] at h₁
    exact DFunLike.congr_fun (h₁.unique h₂) v
  · have e : lift P ∘ (fun x : ℝ × ℝ => (y.1,x)) = fun x =>
        ((0 : Param), P.evalField y.1.1.1 y.1.1.2 (x + offset y.1.2)) := by
      funext x
      simp [lift,translated,hq]
    rw [ite_eq_right hq]
    have h₂ := (hasFDerivAt_const (0 : Param) y.2 (𝕜 := ℝ)).prodMk
      ((((P.evalField_smooth y.1.1.1 y.1.1.2).differentiable (by simp)
        (y.2 + offset y.1.2)).hasFDerivAt).comp y.2
        ((hasFDerivAt_id (𝕜 := ℝ) y.2).add_const (offset y.1.2)))
    rw [e] at h₁
    exact DFunLike.congr_fun (h₁.unique h₂) v

theorem lift_comm_of_smooth {P Q : Term U}
    (h : ContDiff ℝ ∞ (lift P)) (k : ContDiff ℝ ∞ (lift Q)) :
    lift (.comm P Q) = VectorField.lieBracket ℝ (lift P) (lift Q) := by
  funext y
  rw [VectorField.lieBracket]
  change _ = fderiv ℝ (lift Q) y (0,(lift P y).2) -
    fderiv ℝ (lift P) y (0,(lift Q y).2)
  rw [lift_vertical k,lift_vertical h]
  by_cases hq : y.1.2 = 0 <;> apply Prod.ext <;>
    simp [lift,translated,hq,Term.evalField,VectorField.lieBracket]

theorem offset_exp (n : ℤ) (D q : ℝ) (hq : q ≠ 0) :
    Real.exp (-((|n|:ℤ) : ℝ) * (D + -Real.log (q^2))) =
      Real.exp (-((|n|:ℤ) : ℝ) * D) * (q^2)^n.natAbs := by
  rw [mul_add,Real.exp_add,neg_mul_neg,← Nat.cast_natAbs,Real.exp_nat_mul,
    Real.exp_log (sq_pos_of_ne_zero hq)]

theorem offset_phase (n : ℤ) (sine : Bool) (q : ℝ) (hq : q ≠ 0) (x : ℝ × ℝ) :
    field (if sine then imPart (mode n) else rePart (mode n)) (x + offset q) =
    (q^2)^n.natAbs • field (if sine then imPart (mode n) else rePart (mode n)) x := by
  let H := if sine then imPart (mode n) else rePart (mode n)
  have he : (fun u d => H u (d + -Real.log (q^2))) = fun u d => (q^2)^n.natAbs * H u d := by
    funext u d
    cases sine <;> simp only [H,imPart,rePart,mode,wave_im,wave_re,
      Bool.false_eq_true,ite_false,ite_true,offset_exp n d q hq] <;> ring
  obtain ⟨x,D⟩ := x
  change field H ((x,D) + offset q) = _ • field H (x,D)
  rw [show (x,D) + offset q = (x,D + -Real.log (q^2)) by simp [offset],
    ← field_depth_shift, he, field_scale, Pi.smul_apply]

theorem lift_leaf (n : ℤ) (hn : n ≠ 0) (sine : Bool) (a : Slow U) :
    lift (.leaf n hn sine a) = fun y =>
      (0, (a y.1.1.2 * y.1.1.1) • ((y.1.2^2)^n.natAbs •
        field (if sine then imPart (mode n) else rePart (mode n)) y.2)) := by
  funext y
  by_cases hq : y.1.2 = 0
  · have hn' : n.natAbs ≠ 0 := by omega
    simp [lift,translated,hq,zero_pow hn']
  · simp only [lift,translated,ite_eq_right hq,Term.evalField,Pi.smul_apply,
      offset_phase n sine _ hq]

theorem lift_smooth (P : Term U) : ContDiff ℝ ∞ (lift P) := by
  induction P with
  | zero => rw [lift_zero]; exact contDiff_const
  | leaf n hn sine a =>
    let H := if sine then imPart (mode n) else rePart (mode n)
    have h : Smooth H := by
      unfold H
      split
      · exact Complex.imCLM.contDiff.comp (wave_smooth n |n|)
      · exact Complex.reCLM.contDiff.comp (wave_smooth n |n|)
    have ha : ContDiff ℝ ∞ (fun y : E => a y.1.1.2 * y.1.1.1) :=
      (a.smooth.comp contDiff_fst.fst.snd).mul contDiff_fst.fst.fst
    have hq : ContDiff ℝ ∞ (fun y : E => (y.1.2^2)^n.natAbs) :=
      (contDiff_fst.snd.pow 2).pow _
    rw [lift_leaf]
    exact contDiff_const.prodMk (ha.smul (hq.smul (h.field_smooth.comp contDiff_snd)))
  | add P Q ih ik => rw [lift_add]; exact ih.add ik
  | scale a P ih => rw [lift_scale]; exact contDiff_const.smul ih
  | comm P Q ih ik =>
    rw [lift_comm_of_smooth ih ik]
    exact ih.lieBracket_vectorField ik (by simp)

theorem lift_comm (P Q : Term U) :
    lift (.comm P Q) = VectorField.lieBracket ℝ (lift P) (lift Q) :=
  lift_comm_of_smooth (lift_smooth P) (lift_smooth Q)

/-- All three parameters are constant at every intermediate time in a leg. -/
theorem leg_frozen {X : VF} (hX : X ∈ elementary U) {a : ℝ} {u : ℝ → E}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (a • X (u t)) t)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : (u r).1 = (u 0).1 := by
  obtain ⟨n,hn,sine,b,rfl⟩ := hX
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => (u s).1) (0 : Param) (Icc 0 1) t := by
    have hd := (ContinuousLinearMap.fst ℝ Param (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      t (hu t ht)
    simpa [Function.comp_def,lift,translated] using hd.hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Param)) h (fun _ _ => norm_zero.le)
    (left_mem_Icc.mpr zero_le_one) hr
  simpa [sub_eq_zero] using he

theorem Run.frozen {C : Set E} {W : Script} {x y : E}
    (h : Run (elementary U) C W x y) : y.1 = x.1 := by
  induction h with
  | nil => rfl
  | leg hX a u hu _ => exact leg_frozen hX hu 1 (right_mem_Icc.mpr zero_le_one)
  | append _ _ ih ik => exact ik.trans ih

end SingleControl.WavePacket.Word
