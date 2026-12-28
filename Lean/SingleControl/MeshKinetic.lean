module
public import SingleControl.MeshJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Jump law with the original force and both boundary signals -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

theorem ReadsKicked.jump_law (h : ReadsKicked dom Y x f α g τ Q q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation Ω R)
    (hm : Multiplies T (fun t => α t • Y) M) (hp : Transported P M)
    (hc : Continuous α) (hT : 0 < T) (ht : StrictMono τ) (hi : ∀ i, τ i ∈ Ioo 0 T) :
    ∃ (r : Fin n → Scalar Ω) (v : V Ω T) (U : ℝ → H Ω),
      JumpLaw T v (rhs l 1 v (wallLoad dom 1 f g+P v)) U τ (jump dom Q r) ∧
      U 0 = x.val ∧ U T = (recover dom q).val ∧
      ∀ i, Before dom Y 0 x f α g Q τ r U i := by
  unfold ReadsKicked at h
  refine (integrate (dom := dom) (p := p) (Y := Y)
    (T := T) (a := 0) (τ := τ) (x := x) (f := f) (g := g) (α := α) (q := q) (Q := Q)
    hY l hm hc le_rfl hT ht hi h).elim fun r hr => ?_
  refine hr.elim fun u hu => ?_
  refine hu.elim fun U hU => ?_
  have b := hU.1
  have hb := hU.2
  refine (b.toJump hp ht hi).elim fun v hv => ?_
  exact ⟨r,v,U,hv,b.start,b.finish,hb⟩

end SingleControl.Mesh
