module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallEquation
public import Planar.Linearised.WallBoundsSmooth
public import Planar.Linearised.WallDerivativeTime

/-! # Space-time regularity of the bounded-domain Euler solution -/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
set_option maxHeartbeats 900000

theorem smooth_advection (m : ℕ) {n : ℕ} {v : ℝ → State dom (m+1)}
    (h : ContDiffOn ℝ n v (Icc 0 S)) :
    ContDiffOn ℝ n (fun t => A.advection hv m (A.flow.transport.clip t) (v t)) (Icc 0 S) := by
  simp only [advection,Kernel.clip_eq,add_apply]
  exact (smooth_multiply dom A.flow.time (a := fun t x => (V t x).1) hv.fst m
    ((partialD dom m (1,0)).contDiff.comp_contDiffOn h)).add
    (smooth_multiply dom A.flow.time (a := fun t x => (V t x).2) hv.snd m
      ((partialD dom m (0,1)).contDiff.comp_contDiffOn h))

theorem smooth_correction (m : ℕ) {n : ℕ} {w : ℝ → State dom m}
    (h : ContDiffOn ℝ n w (Icc 0 S)) :
    ContDiffOn ℝ n (fun t => (A.correction hv m).op (A.flow.transport.clip t) (w t))
      (Icc 0 S) := by
  let a := fun (i : Fin 2) (t : ℝ) (x : Plane) => gradient (planarCurl (V t)) x i
  have ha (i : Fin 2) : ContDiff ℝ ∞ (Function.uncurry (a i)) := gradient_smooth hv i
  let M := fun i => (Sobolev.multiplier_ae dom S (ha i) m).choose
  choose K hK using biot dom m
  have hh (i : Fin 2) : ContDiffOn ℝ n
      (fun t => (M i).op (A.flow.transport.clip t) (K i (w t))) (Icc 0 S) :=
    smooth_multiply dom A.flow.time (ha i) m ((K i).contDiff.comp_contDiffOn h)
  apply ((hh 0).add (hh 1)).congr
  intro r _
  let t := A.flow.transport.clip r
  let u := curlVelocity dom (scalar dom m (w r))
  have he (i : Fin 2) : ⇑(scalar dom m ((M i).op t (K i (w r)))) =ᵐ[volume.restrict Ω]
      fun x => a i t x * u x i := by
    refine ((Sobolev.multiplier_ae dom S (ha i) m).choose_spec t (K i (w r))).trans ?_
    rw [hK]
    filter_upwards [component_ae Ω i u] with x hx
    exact congrArg (a i t x * ·) hx
  apply scalar_injective dom m
  rw [A.correction_scalar,map_add]
  apply Lp.ext
  refine (A.formula t _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [he 0,he 1] with x h0 h1
  simp only [Pi.add_apply,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  exact (congrArg₂ (· + ·) h0 h1).symm

variable {b : ℝ → Smooth}

theorem orbit_smooth (x : Smooth) (hb : SmoothCurve dom S b) (s : I) (m : ℕ) :
    ContDiffOn ℝ ∞ (A.orbit hv x hb s m) (Icc 0 S) := by
  rcases A.flow.time.eq_or_lt with h0 | hS
  · apply (contDiffOn_const (c := A.orbit hv x hb s m 0)).congr
    intro t ht
    rw [show t = 0 from le_antisymm (ht.2.trans h0.ge) ht.1]
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    have hc : Continuous (fun t => (s,A.flow.transport.clip t)) :=
      continuous_const.prodMk A.flow.transport.clip_continuous
    exact ((A.higher hv m (ofSmooth dom m x) (source hb m)).continuous.comp hc).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hS)]
    refine ⟨fun t ht => (A.orbit_derivative hv x hb s m t ht).differentiableWithinAt,
      by simp,?_⟩
    have hd := ((contDiffOn_infty.mp (hb m) n).sub (A.smooth_correction hv m (ih m))).sub
      (A.smooth_advection hv m (ih (m+1)))
    exact hd.congr fun t ht => (A.orbit_derivative hv x hb s m t ht).derivWithin
      (uniqueDiffOn_Icc hS t ht)

include hv in
/-- The continuous L² solution has a jointly smooth representative
on the closed slab, without a trace constraint on the scalar data. -/
theorem solution_smooth (x : Smooth) (hb : SmoothCurve dom S b) (s : I) :
    ∃ f : ℝ → Plane → ℝ, (∀ t : I,
      ⇑(A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,t)) =ᵐ[volume.restrict Ω] f t)
      ∧ ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 S ×ˢ closure Ω) := by
  obtain ⟨f,he,hh⟩ := reconstruct_smooth dom (S := S)
    (fun r => A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb) (s,A.flow.transport.clip r))
    (fun m => ⟨A.orbit hv x hb s m,A.orbit_smooth hv x hb s m,
      fun r _ => A.orbit_scalar hv x hb s m r⟩)
  refine ⟨f,fun t => ?_,hh⟩
  simpa only [Kernel.clip_eq] using he t t.property

end Planar.Linearised.Wall.Operators
