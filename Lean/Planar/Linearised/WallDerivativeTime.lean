module

public import Planar.Linearised.WallDerivativeLift
public import Planar.Linearised.WallDerivativeProduct

/-! # Time regularity of multiplication in the bounded domain

Every time derivative of a scalar coefficient has the same spatial
multiplication estimate. First fix the argument and pass the derivative
from smooth restrictions by density. The product rule gives the result
along arbitrary differentiable curves of completed jets.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {S : ℝ} {a : ℝ → Plane → ℝ}
local notation "I" => Time S
set_option maxHeartbeats 850000

theorem multiplier_smooth (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) (t : I) (v : Smooth) :
    (multiplier_ae dom S ha m).choose.op t (ofSmooth dom m v) =
      ofSmooth dom m (multiply ha t v) := by
  apply scalar_injective dom m
  apply Lp.ext
  filter_upwards [(multiplier_ae dom S ha m).choose_spec t (ofSmooth dom m v),
    scalar_ae dom m v, scalar_ae dom m (multiply ha t v)] with x hx hv ho
  rw [hx,hv,ho]
  rfl

theorem multiplier_derivative (hS : 0 ≤ S) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ) :
    ∃ (b : ℝ → Plane → ℝ) (hb : ContDiff ℝ ∞ (Function.uncurry b)),
      ∀ t ∈ Icc 0 S, ∀ v : State dom m,
        HasDerivWithinAt
          (fun r => (multiplier_ae dom S ha m).choose.op (projIcc 0 S hS r) v)
          ((multiplier_ae dom S hb m).choose.op (projIcc 0 S hS t) v) (Icc 0 S) t := by
  let F : ℝ → Smooth := fun r =>
    ⟨a r, ha.comp ((contDiff_const (c := r)).prodMk contDiff_id)⟩
  obtain ⟨G,hG,hg,_⟩ := smooth_tangent dom m F ha
  let b := fun r => (G r).val
  have hb : ContDiff ℝ ∞ (Function.uncurry b) := hG
  refine ⟨b,hb,fun t ht v => Perturbation.time_derivative hS
    (multiplier_ae dom S ha m).choose (multiplier_ae dom S hb m).choose
    (ofSmooth dom m) (dense dom m) ?_ t ht v⟩
  intro w
  obtain ⟨g,_,hd,hDer⟩ := smooth_tangent dom m (fun r => multiply ha r w)
    (ha.mul ((smooth w).comp contDiff_snd))
  refine ⟨fun r => ofSmooth dom m (multiply ha r w), fun u => ?_⟩
  rw [multiplier_smooth dom ha,multiplier_smooth dom hb]
  have he : g u = multiply hb u w := by
    apply Subtype.ext
    funext x
    exact (hd u x).unique ((hg u x).mul_const (w.val x))
  rw [← he]
  exact ⟨rfl,hDer u⟩

theorem smooth_multiply (hS : 0 ≤ S) (ha : ContDiff ℝ ∞ (Function.uncurry a)) (m : ℕ)
    {n : ℕ} {v : ℝ → State dom m} (hv : ContDiffOn ℝ n v (Icc 0 S)) :
    ContDiffOn ℝ n (fun r => (multiplier_ae dom S ha m).choose.op (projIcc 0 S hS r) (v r))
      (Icc 0 S) := by
  rcases hS.eq_or_lt with hs | hs
  · apply (contDiffOn_const (c := (multiplier_ae dom S ha m).choose.op
      (projIcc 0 S hS 0) (v 0))).congr
    intro t ht
    rw [show t = 0 from le_antisymm (ht.2.trans hs.ge) ht.1]
  induction n generalizing a v with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (multiplier_ae dom S ha m).choose.strong.comp_continuousOn
      ((show Continuous (projIcc 0 S hS) from continuous_projIcc).continuousOn.prodMk hv.continuousOn)
  | succ n ih =>
    obtain ⟨b,hb,hd⟩ := multiplier_derivative dom hS ha m
    let M := (multiplier_ae dom S ha m).choose
    have hv' (t : ℝ) (ht : t ∈ Icc 0 S) :=
      (hv.differentiableOn (by simp) t ht).hasDerivWithinAt
    have he (t : ℝ) (ht : t ∈ Icc 0 S) :=
      Perturbation.product_rule hS M (hv' t ht) (hd t ht (v t))
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hs)]
    refine ⟨fun t ht => (he t ht).differentiableWithinAt,by simp,?_⟩
    have hdv : ContDiffOn ℝ n (derivWithin v (Icc 0 S)) (Icc 0 S) :=
      hv.derivWithin (uniqueDiffOn_Icc hs) (by rw [Nat.cast_succ])
    have hc := (ih ha hdv).add (ih hb (hv.of_le (by rw [Nat.cast_succ]; exact le_self_add)))
    exact hc.congr fun t ht => (he t ht).derivWithin (uniqueDiffOn_Icc hs t ht)

end Planar.Linearised.Wall.Sobolev
