module
public import SingleControl.JointWallDelayActs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The common terminal control after waiting for compact incoming data -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


theorem LocalTraces.after_delay (h : LocalTraces dom c Y φ)
    (hm : Elementary dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 < a) (hd : 0 < d) (hba : b ≤ a)
    {P : Set (Data Ω d)} (hc : IsCompact P) (hD : Starts dom a P D) (hη : 0 < η) :
    SteerTests dom m φ 1 (a+d) b η D := by
  intro W hW ε he
  obtain ⟨ψ,hψ,hn,hp,hi⟩ := h.injectable hY hφ
  obtain ⟨u⟩ := plan_tests dom hψ hn hp le_rfl hd hc hW hη (half_pos he)
  obtain ⟨α,B,β,_,_,_,hA,Z,hZ⟩ := assemble hm hi hc hW.1 hη u
  have hh := delayed_family ha.le hd (earlier hA u.start.1.le)
  refine ⟨_,earlier hh hba,ε/2,half_lt_self he,?_⟩
  intro r hr
  obtain ⟨x,hx,hf,q,hq,p,hp,hx',hf'⟩ := hD _ hr
  let i : P := ⟨p,hp⟩
  refine ⟨⟨fun y => reconstruction dom.curl_bijective (Z (i,y)),
    (reconstruction dom.curl_bijective).continuous.comp
      (Z.continuous.comp (continuous_const.prodMk continuous_id))⟩,?_,
    fun y => (u.follows_close hψ hp (hZ i y).2).le⟩
  intro y
  have hs := (hZ i y).1.force (T := d) le_rfl le_rfl hf'
  change Acts dom c Y φ 0 d (fun t => r.2 (a+t)) (α+B y+β) p.1 (Z (i,y)) at hs
  rw [hx'] at hs
  have hz := hs.after_gap ha hd hη (hh.valid y) hq
  rw [← hx]
  exact hz.endpoint hY hφ hne ha (lt_add_of_pos_right _ hd) (hh.valid y) hf.coeFn_toLp

end SingleControl.JointWall
