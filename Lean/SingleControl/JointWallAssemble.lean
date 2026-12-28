module
public import SingleControl.JointWallLast

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Meeting the intermediate tolerances with one physical scalar family -/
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


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.Approximation
variable {W : Set (TestSpace Ω)}


theorem assemble (hm : Elementary dom c Y φ) (hi : Injectable dom c Y φ ψ)
    (hc : IsCompact P) (hw : IsCompact W) (hη : 0 < η) (u : TestPlan dom ψ P W b η ε) :
    ∃ α B β, Admissible (u.run.b-u.run.r^2) u.a η α ∧
      Family W u.run.b (u.run.b-u.run.r^2) η B ∧ Admissible T u.run.b η β ∧
      Family W T u.a η (fun y => α + B y + β) ∧
      ∃ Z : C(P × W,Scalar Ω), ∀ (p : P) (y : W),
        Acts dom c Y φ 0 T p.val.2 (α+B y+β) p.val.1 (Z (p,y)) ∧
        u.run.follows p.val (u.lift y) (reconstruction dom.curl_bijective (Z (p,y))) := by
  obtain ⟨α,hα,X,hX⟩ := hm.prepare hc hη u.run.aux.pre
  obtain ⟨B,hB,R,hR⟩ := hi.stage hc hw hη u X
  obtain ⟨β,hβ,Z,s,hs,hZ⟩ := hm.last hc hw hη u R
  have ha := u.run.aux.pre.start.le
  have hb := u.run.aux.pre.interval.le
  have hd := sub_le_self u.run.b (sq_nonneg u.run.r)
  have ht := u.run.time.2.le
  have hf := append_family ha hb hd (common W hα) hB
  refine ⟨α,B,β,hα,hB,hβ,append_family ha (hb.trans hd) ht hf (common W hβ),Z,?_⟩
  intro p y
  obtain ⟨hx,hx'⟩ := hX p
  obtain ⟨hr,hr'⟩ := hR p y
  obtain ⟨hz,v,hv,hg⟩ := hZ (p,y)
  have hk := hx.append (whole ha hα) (hB.valid y) (ha.trans hb) hd hr
  obtain ⟨z,hz',_⟩ := u.run.robust p.property (mem_range_self y) hx'
  exact ⟨hk.append (whole ha (hf.valid y)) hβ (ha.trans (hb.trans hd)) ht hz,
    X p,hx',z,hz',R (p,y),hr' z hz',v,hv,s,hs,_,hg,rfl⟩

end SingleControl.JointWall
