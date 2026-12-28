module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Stream
public import FlowAnalysis.PeriodicFlowJacobian

/-! # Liouville's identity in two space dimensions on an open set

Only the values of the velocity and its divergence inside the fluid
are used. The smooth extension outside can have nonzero divergence.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.PeriodicFlowJacobian (hasDerivAt_planeDet determinant_trace_identity
  linearMap_det_eq_planeDet)
open FlowAnalysis.PhysicalStress (divergence directional)
open scoped ContDiff Topology Interval ENNReal
variable {Ω : Set Plane} {V F : ℝ → Plane → Plane} {s t S : ℝ}
set_option maxHeartbeats 1700000

private def partialAt (G : ℝ × Plane → Plane) (e : ℝ × Plane) (p : ℝ × Plane) :=
  fderiv ℝ G p e

private theorem mixed (G : ℝ × Plane → Plane) (h : ContDiff ℝ ∞ G)
    (e d p : ℝ × Plane) :
    fderiv ℝ (partialAt G e) p d = fderiv ℝ (partialAt G d) p e := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have hp (w : ℝ × Plane) : fderiv ℝ (partialAt G w) p = _ :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  rw [hp,hp]
  have he := (h.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) d e
  simpa using he

private theorem direction (G : ℝ × Plane → Plane) (h : ContDiff ℝ ∞ G)
    (x : Plane) (t : ℝ) (e : Plane) :
    fderiv ℝ (fun y => G (t,y)) x e = partialAt G (0,e) (t,x) := by
  have he := (h.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  change fderiv ℝ (G ∘ fun y => (t,y)) x e = _
  rw [he.fderiv]
  rfl

private theorem time_partial (G : ℝ × Plane → Plane) (h : ContDiff ℝ ∞ G)
    (x : Plane) (t : ℝ) :
    HasDerivAt (fun r => G (r,x)) (partialAt G (1,0) (t,x)) t :=
  (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem vary (ho : IsOpen Ω) (h : ContDiff ℝ ∞ (Function.uncurry F))
    (hv : ContDiff ℝ ∞ (V t)) (ht : ∀ x ∈ Ω, HasDerivAt (fun r => F r x) (V t (F t x)) t)
    {x : Plane} (hx : x ∈ Ω) (e : Plane) :
    HasDerivAt (fun r => fderiv ℝ (F r) x e)
      (fderiv ℝ (V t) (F t x) (fderiv ℝ (F t) x e)) t := by
  let G := Function.uncurry F
  have hd (d : ℝ × Plane) : ContDiff ℝ ∞ (partialAt G d) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have ht' := time_partial _ (hd (0,e)) x t
  unfold partialAt at ht'
  rw [show fderiv ℝ (fun p => fderiv ℝ G p (0,e)) (t,x) (1,0) =
    fderiv ℝ (partialAt G (1,0)) (t,x) (0,e) from mixed G h _ _ _,
    ← show fderiv ℝ (fun y => partialAt G (1,0) (t,y)) x e =
      fderiv ℝ (partialAt G (1,0)) (t,x) (0,e) from direction _ (hd _) _ _ _] at ht'
  have he : (fun y => partialAt G (1,0) (t,y)) =ᶠ[𝓝 x] (V t) ∘ (F t) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (time_partial G h y t).unique (ht y hy)
  have hf : ContDiff ℝ ∞ (F t) := h.comp (contDiff_const.prodMk contDiff_id)
  rw [he.fderiv_eq,fderiv_comp x (hv.differentiable (by simp) _) (hf.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply] at ht'
  have eq (r : ℝ) : fderiv ℝ (F r) x e = fderiv ℝ G (r,x) (0,e) := direction G h x r e
  exact (show (fun r => fderiv ℝ G (r,x) (0,e)) = (fun r => fderiv ℝ (F r) x e)
    from (funext eq).symm) ▸ ht'

theorem determinant_one (ho : IsOpen Ω) (h : ContDiff ℝ ∞ (Function.uncurry F))
    (hv : ∀ r ∈ Icc 0 S, ContDiff ℝ ∞ (V r))
    (ht : ∀ r ∈ Icc 0 S, ∀ x ∈ Ω, HasDerivAt (fun a => F a x) (V r (F r x)) r)
    (hi : ∀ r ∈ Icc 0 S, MapsTo (F r) Ω Ω)
    (hz : ∀ r ∈ Icc 0 S, ∀ x ∈ Ω, divergence (V r) x = 0)
    (hs : s ∈ Icc 0 S) (hb : t ∈ Icc 0 S) (hf : F s = id) {x : Plane} (hx : x ∈ Ω) :
    (fderiv ℝ (F t) x).det = 1 := by
  let d := fun r => (fderiv ℝ (F r) x).det
  have hd (r : ℝ) (hr : r ∈ [[s,t]]) : HasDerivAt d 0 r := by
    have hm := uIcc_subset_Icc hs hb hr
    have he := vary ho h (hv r hm) (ht r hm) hx
    have hp := hasDerivAt_planeDet _ _ _ _ r (he (1,0)) (he (0,1))
    rw [determinant_trace_identity] at hp
    have hu := hz r hm _ (hi r hm hx)
    have hg := (hv r hm).differentiable (by simp) (F r x)
    simp only [FlowAnalysis.PhysicalStress.divergence,directional,fderiv.fst hg,fderiv.snd hg,
      ContinuousLinearMap.comp_apply] at hu
    change (fderiv ℝ (V r) (F r x) (1,0)).1 + (fderiv ℝ (V r) (F r x) (0,1)).2 = 0 at hu
    rw [hu,zero_mul] at hp
    simpa only [d,linearMap_det_eq_planeDet] using hp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at he
  change d t = 1
  rw [he]
  simp [d,hf,linearMap_det_eq_planeDet,FlowAnalysis.FlowAccessibility.planeDet]

end Planar.Linearised.Wall
