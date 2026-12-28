module
public import SingleControl.MeshSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Error accumulation over consecutive intervals -/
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
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse (primitive)
variable {B' : L → ℝ → ℝ} {v l : ℝ}

theorem Budget.join (h : Budget a b A B w e) (h' : Budget b T A B' v l)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T) :
    Budget a T A (B+B') (w+v) (e+l) := by
  have hu : Supported a b B := h.program
  have hv : Supported b T B' := h'.program
  have hp (y) (t) : primitive ((B+B') y) t = primitive (B y) t + primitive (B' y) t :=
    primitive_sum (hu.smooth y).continuous (hv.smooth y).continuous t
  refine ⟨hu.join hv ha hab ht,?_,?_⟩
  · intro y
    rw [hp,hu.later y ht,h.total,h'.total]
    ring
  intro y t ht'
  rw [hp]
  rcases le_total t b with hb|hb
  · obtain ⟨_,_,h₂⟩ := hv.piece y
    have hl := (abs_nonneg _).trans (h'.bound y b (left_mem_Icc.mpr ht))
    rw [h₂.prior (ha.trans hab) hb,add_zero]
    exact (h.bound y t ⟨ht'.1,hb⟩).trans (le_add_of_nonneg_right hl)
  rw [hu.later y hb]
  have heq : primitive (B y) b + primitive (B' y) t - (primitive (A y) t - primitive (A y) a) =
      (primitive (B y) b - (primitive (A y) b - primitive (A y) a)) +
      (primitive (B' y) t - (primitive (A y) t - primitive (A y) b)) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (h.bound y b (right_mem_Icc.mpr hab))
    (h'.bound y t ⟨hb,ht'.2⟩))

end SingleControl.Mesh
