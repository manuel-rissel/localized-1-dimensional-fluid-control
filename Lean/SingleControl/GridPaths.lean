module
public import SingleControl.Core
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-! # Connectedness after square subdivision -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open Relation

variable {N : ℕ} {I : Type} {z : I → Index}

abbrev Digit (N : ℕ) := Fin N × Fin N

def offset (i : Index) (k : Digit N) : Index :=
  (i.1*N+k.1, i.2*N+k.2)

def fineLink (z : I → Index) (a b : I × Digit N) : Prop :=
  Adj (offset (z a.1) a.2) (offset (z b.1) b.2)

theorem adjacent_back {i j : Index} (h : Adj i j) : Adj j i := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans h'⟩
  · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans h'⟩

theorem back {a b : I × Digit N} (h : ReflTransGen (fineLink z) a b) :
    ReflTransGen (fineLink z) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (adjacent_back h) ih

theorem walk {X : Type} {R : X → X → Prop} (p : Fin N → X)
    (h : ∀ a b : Fin N, a.val + 1 = b.val → R (p a) (p b))
    (hn : 0 < N) (k : Fin N) : ReflTransGen R (p ⟨0,hn⟩) (p k) := by
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero => exact .refl
  | succ k ih => exact (ih (by omega)).tail (h _ _ rfl)

def base (hn : 0 < N) : Digit N := (⟨0,hn⟩,⟨0,hn⟩)

theorem local_path (z : I → Index) (hn : 0 < N) (i : I) (k : Digit N) :
    ReflTransGen (fineLink z) (i,base hn) (i,k) := by
  let l : Fin N := ⟨0,hn⟩
  have hx : ReflTransGen (fineLink z) (i,l,l) (i,k.1,l) := by
    apply walk (fun x => (i,x,l)) _ hn
    intro a b hab
    refine Or.inr ⟨rfl,?_⟩
    simp only [offset,add_sub_add_left_eq_sub]
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
    omega
  apply hx.trans
  apply walk (fun y => (i,k.1,y)) _ hn k.2
  intro a b hab
  refine Or.inl ⟨rfl,?_⟩
  simp only [offset,add_sub_add_left_eq_sub]
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  omega

theorem crossing (hn : 0 < N) {i j : Index} (h : Adj i j) :
    ∃ u v : Digit N, Adj (offset i u) (offset j v) := by
  let l : Fin N := ⟨0,hn⟩
  let r : Fin N := ⟨N-1,by omega⟩
  have hr : (r.val:ℤ) = (N:ℤ)-1 := by dsimp [r]; omega
  have hl : (l.val:ℤ) = 0 := by simp [l]
  rcases h with ⟨he,ha⟩|⟨he,ha⟩
  · rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ha with h'|h'
    · refine ⟨(l,l),(l,r),Or.inl ⟨by simp [offset,he],?_⟩⟩
      simp only [offset,hl,hr,show i.2 = j.2+1 by omega]
      ring_nf
      norm_num
    · refine ⟨(l,r),(l,l),Or.inl ⟨by simp [offset,he],?_⟩⟩
      simp only [offset,hl,hr,show j.2 = i.2+1 by omega]
      ring_nf
      norm_num
  · rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ha with h'|h'
    · refine ⟨(l,l),(r,l),Or.inr ⟨by simp [offset,he],?_⟩⟩
      simp only [offset,hl,hr,show i.1 = j.1+1 by omega]
      ring_nf
      norm_num
    · refine ⟨(r,l),(l,l),Or.inr ⟨by simp [offset,he],?_⟩⟩
      simp only [offset,hl,hr,show j.1 = i.1+1 by omega]
      ring_nf
      norm_num

theorem joins (hn : 0 < N) (hc : ∀ i j, ReflTransGen (fun a b => Adj (z a) (z b)) i j)
    (i j : I × Digit N) : ReflTransGen (fineLink z) i j := by
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  have paths (a b : I) (h : ReflTransGen (fun a b => Adj (z a) (z b)) a b) :
      ReflTransGen (fineLink z) (a,base hn) (b,base hn) := by
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      obtain ⟨p,q,hpq⟩ := crossing hn huv
      have he : fineLink z (u,p) (v,q) := hpq
      exact ((ih.trans (local_path z hn u p)).tail he).trans (back (local_path z hn v q))
  exact (back (local_path z hn i k)).trans ((paths i j (hc i j)).trans (local_path z hn j l))

end SingleControl.Lattice
