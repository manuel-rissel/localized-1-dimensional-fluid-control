module

public import Planar.InteriorProof.Suspension

/-! # Classical trajectories for the rotating backgrounds -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open SmoothFlow
variable {Z : SmoothFlow.VectorField (ℝ × Plane)}
  {V : ℝ → Plane → Plane} {dom : Domain Ω Γ} {Y : Motion Ω} {S : ℝ}

def motionMap (Z : SmoothFlow.VectorField (ℝ × Plane)) (s t : ℝ) (x : Plane) :=
  (flow Z (s-t) (t,x)).2

theorem motion_time (hz : ∀ p, (Z.value p).1 = 1) (s t : ℝ) (x : Plane) :
    flow Z (s-t) (t,x) = (s,motionMap Z s t x) :=
  Prod.ext (by rw [flow_clock hz, sub_add_cancel]) rfl

theorem motion_identity (Z : SmoothFlow.VectorField (ℝ × Plane)) (t : ℝ) (x : Plane) :
    motionMap Z t t x = x := by rw [motionMap,sub_self,flow_zero]

theorem motion_comp (hz : ∀ p, (Z.value p).1 = 1) (s r t : ℝ) (x : Plane) :
    motionMap Z s r (motionMap Z r t x) = motionMap Z s t x := by
  rw [motionMap,← motion_time hz,← flow_add,sub_add_sub_cancel]
  rfl

theorem motion_inside (hz : ∀ p, (Z.value p).1 = 1)
    (ho : ∀ t x, x ∉ Ω → Z.value (t,x) = (1,0)) (s t : ℝ) :
    MapsTo (motionMap Z s t) Ω Ω := by
  intro x hx
  by_contra h
  have he : motionMap Z t s (motionMap Z s t x) = motionMap Z s t x := by
    rw [motionMap,flow_exterior ho _ _ h]
  rw [motion_comp hz,motion_identity] at he
  exact h (he ▸ hx)

theorem motion_tangent {t : ℝ} {x : Plane} :
    HasDerivAt (fun s => motionMap Z s t x) (Z.value (t,x)).2 t := by
  have h := flow_hasDerivAt Z (t-t) (t,x)
  have hd := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t
    (h.comp_sub_const t t)
  rw [sub_self,flow_zero] at hd
  exact hd

theorem compact_characteristics (dom : Domain Ω Γ) (S : ℝ)
    (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ho : ∀ t x, x ∉ Ω → V t x = 0) : ∃ Φ, Characteristics Ω S V Φ := by
  obtain ⟨Z,hz,he,hv'⟩ := suspension dom S hv ho
  refine ⟨motionMap Z,?_,motion_identity Z,motion_comp hz,motion_inside hz he,?_⟩
  · intro s
    exact ((flow_contDiff Z).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_id)).snd
  · intro t ht x hx
    rw [← hv' t ht x hx]
    exact motion_tangent

theorem compact_rich (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ho : ∀ t x, x ∉ Ω → V t x = 0)
    (he : ∀ t, Velocity dom (Y.q t) (V t)) (t S : ℝ) :
    Rich dom (Y.shift t) S := by
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun r => V (t+r))) :=
    hv.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  obtain ⟨Φ,hΦ⟩ := compact_characteristics dom S hc (fun _ => ho _)
  exact rich_of_characteristics hΦ (fun r _ => he (t+r))

end Planar.Interior.Passage
