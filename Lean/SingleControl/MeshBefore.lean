module
public import SingleControl.MeshCons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Keeping pre-jump intervals and the left and right values -/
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

def jump (dom : Domain Ω Γ) (Q : Scalar Ω →L[ℝ] Scalar Ω)
    (r : Fin n → Scalar Ω) (i : Fin n) :=
  (recover dom (Q (r i))).val - (recover dom (r i)).val

/-- A full interval before a jump, including its left value and the
actual right value of the global representative. -/
def Before (dom : Domain Ω Γ) (Y : H Ω) (a : ℝ) (x : Solenoidal Ω) (f : Drive Ω T)
    (α : ℝ → ℝ) (g : Signals c T) (Q : Scalar Ω →L[ℝ] Scalar Ω)
    (τ : Fin n → ℝ) (r : Fin n → Scalar Ω) (U : ℝ → H Ω) (i : Fin n) : Prop :=
  U (τ i) = (recover dom (Q (r i))).val ∧
  ∃ s x', a ≤ s ∧ s < τ i ∧ (∀ j, j < i → τ j ≤ s) ∧
    ((s = a ∧ x' = x) ∨ ∃ j, j < i ∧ s = τ j ∧ x' = recover dom (Q (r j))) ∧
    ReadsPart dom Y s (τ i) x' f α g (r i) ∧
    ∃ W, ContinuousOn W (Icc s (τ i)) ∧ W (τ i) = (recover dom (r i)).val ∧
      EqOn U W (Ico s (τ i)) ∧ LocalPath dom Y s (τ i) x' f α g W

variable {τ' : Fin (n+1) → ℝ} {r : Fin (n+1) → Scalar Ω}

theorem before_cons (hm : StrictMono τ') (ha : a < τ' 0)
    (h : ReadsPart dom Y a (τ' 0) x f α g (r 0))
    (hl : LocalPath dom Y a (τ' 0) x f α g U)
    (hc : ContinuousOn U (Icc a (τ' 0))) (he : U (τ' 0) = (recover dom (r 0)).val)
    (hs : W (τ' 0) = (recover dom (Q (r 0))).val)
    (hv : ∀ i, Before dom Y (τ' 0) (recover dom (Q (r 0))) f α g Q
      (fun j : Fin n => τ' j.succ) (fun j => r j.succ) W i) :
    ∀ i, Before dom Y a x f α g Q τ' r (graft (τ' 0) U W) i := by
  intro i
  cases i using Fin.cases with
  | zero =>
    exact ⟨(graft_right le_rfl).trans hs,a,x,le_rfl,ha,
      fun j hj => False.elim ((Fin.zero_le j).not_gt hj),Or.inl ⟨rfl,rfl⟩,h,U,hc,he,
      fun t ht => graft_left ht.2,hl⟩
  | succ i =>
    obtain ⟨h₀,s,x',hs',ht,hp,hx,hr,V,hc',hv',hg,hl'⟩ := hv i
    refine ⟨(graft_right (hm (Fin.succ_pos i)).le).trans h₀,s,x',ha.le.trans hs',ht,
      ?_,?_,hr,V,hc',hv',fun t ht' => (graft_right (hs'.trans ht'.1)).trans (hg ht'),hl'⟩
    · intro j hj
      cases j using Fin.cases with
      | zero => exact hs'
      | succ j => exact hp j (Fin.succ_lt_succ_iff.mp hj)
    right
    rcases hx with hx|⟨j,hj,hx⟩
    · exact ⟨0,Fin.succ_pos i,hx⟩
    exact ⟨j.succ,Fin.succ_lt_succ_iff.mpr hj,hx⟩

end SingleControl.Mesh
