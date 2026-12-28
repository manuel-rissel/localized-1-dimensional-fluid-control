module
public import SingleControl.MeshBefore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Time integration along an arbitrary mesh of physical jumps -/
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

theorem integrate (hY : ProfileLift p Y) (l : VelocityInterpolation Ω R)
    (hm : Multiplies T (fun t => α t • Y) M) (hc : Continuous α)
    (ha : 0 ≤ a) (hT : a < T) (ht : StrictMono τ) (hi : ∀ i, τ i ∈ Ioo a T)
    (h : ReadList dom Y f α g Q a x (List.ofFn τ) q) :
    ∃ (r : Fin n → Scalar Ω) (u : ℝ → X Ω) (U : ℝ → H Ω),
      Balance l (wallLoad dom 1 f g) M a u U x.val (recover dom q).val τ (jump dom Q r) ∧
      ∀ i, Before dom Y a x f α g Q τ r U i := by
  induction n generalizing a x with
  | zero =>
    rw [List.ofFn_zero,ReadList] at h
    obtain ⟨u,U,hu,_⟩ := h.interval hY l hm hc ha le_rfl
    refine ⟨Fin.elim0,u,U,⟨hu.graph,hu.load,hu.start,hu.finish,hu.tangent,hu.agrees,
      fun t ht z => ?_⟩,fun i => Fin.elim0 i⟩
    simpa using hu.equation t ht z
  | succ n ih =>
    rw [List.ofFn_succ,ReadList] at h
    obtain ⟨w,hw,h'⟩ := h
    obtain ⟨u,U,hu,h₁⟩ := hw.interval hY l hm hc ha (hi 0).2.le
    have hv (i : Fin n) : τ i.succ ∈ Ioo (τ 0) T := ⟨ht (Fin.succ_pos i),(hi _).2⟩
    obtain ⟨r,v,W,hv',hW⟩ := ih (ha.trans (hi 0).1.le) (hi 0).2
      (show StrictMono (fun i : Fin n => τ i.succ) from fun i j hij =>
        ht (Fin.succ_lt_succ_iff.mpr hij)) hv h'
    let r' : Fin (n+1) → Scalar Ω := Fin.cons w r
    refine ⟨r',graft (τ 0) u v,graft (τ 0) U W,?_,?_⟩
    · apply Balance.cons ht (hi 0).1 (hi 0).2 hu
      have he : (recover dom w).val + jump dom Q r' 0 = (recover dom (Q w)).val := by
        simp [jump,r']
      rw [he]
      simpa only [jump,r',Fin.cons_succ] using! hv'
    exact before_cons ht (hi 0).1 hw h₁ hu.continuous hu.finish hv'.start hW

end SingleControl.Mesh
