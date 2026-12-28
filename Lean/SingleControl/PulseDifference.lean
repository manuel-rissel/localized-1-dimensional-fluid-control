module

public import SingleControl.PulseCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite differences in the drift parameter

The normalized differences commute. Applying them to a function times
the parameter introduces one term of one lower order for every increment.
The commutator bound is stated without differentiability assumptions.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Difference
open Set Filter Topology Real

def delta (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h) - f x)/h

def iter : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: l, f => delta h (iter l f)

def small (l : List ℝ) : Prop := ∀ h ∈ l, |h| ≤ 1

def bound (f : ℝ → ℝ) (n : ℕ) (R C : ℝ) :=
  ∀ l : List ℝ, l.length = n → small l → ∀ x : ℝ, |x| ≤ R → |iter l f x| ≤ C

def allBounds (f : ℝ → ℝ) :=
  ∀ n : ℕ, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ bound f n R C

variable {f g : ℝ → ℝ} {h k x C R : ℝ}

lemma small_cons {l : List ℝ} : small (h::l) ↔ |h| ≤ 1 ∧ small l := by
  simp [small]

lemma commute (h k : ℝ) (f : ℝ → ℝ) :
    delta h (delta k f) = delta k (delta h f) := by
  funext x
  simp only [delta,add_assoc,add_comm h k]
  ring

lemma commute_iter (h : ℝ) (l : List ℝ) (f : ℝ → ℝ) :
    delta h (iter l f) = iter l (delta h f) := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [iter,commute,ih,iter]

lemma iter_add (l : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    iter l (fun y => f y + g y) x = iter l f x + iter l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih => simp only [iter,delta,ih]; ring

lemma iter_const_mul (l : List ℝ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iter l (fun y => a * f y) x = a * iter l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih => simp only [iter,delta,ih]; ring

lemma iter_translate (l : List ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iter l (fun y => f (y+h)) x = iter l f (x+h) := by
  induction l generalizing x with
  | nil => rfl
  | cons k l ih => simp only [iter,delta,ih,add_assoc,add_comm h k]

lemma iter_const (l : List ℝ) (a x y : ℝ) :
    iter l (fun _ => a) x = iter l (fun _ => a) y := by
  induction l generalizing x y with
  | nil => rfl
  | cons h l ih =>
    simp only [iter,delta,ih (x+h) x,ih (y+h) y,sub_self]

lemma iter_translate_outer (l : List ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    iter l (delta h f) x = iter (h::l) f x := by
  rw [← commute_iter,iter]

lemma bound.delta {n : ℕ} (hf : bound f (n+1) R C) (hh : |h| ≤ 1) :
    bound (delta h f) n R C := by
  intro l hl hs x hx
  rw [iter_translate_outer]
  exact hf _ (by simp [hl]) (small_cons.mpr ⟨hh,hs⟩) x hx

lemma commutator (l : List ℝ) (hs : small l) (hf : bound f (l.length-1) (R+1) C)
    (hC : 0 ≤ C) (hx : |x| ≤ R) :
    |iter l (fun y => y * f y) x - x * iter l f x| ≤ l.length * C := by
  induction l generalizing f with
  | nil => simp [iter]
  | cons h l ih =>
    rw [List.length_cons,Nat.add_sub_cancel] at hf
    obtain ⟨hh,hl⟩ := small_cons.mp hs
    by_cases hz : h = 0
    · simp only [iter,delta,hz,div_zero,mul_zero,sub_zero,abs_zero]
      positivity
    have he : delta h (fun y => y * f y) = fun y => y * delta h f y + f (y+h) := by
      funext y
      unfold delta
      field_simp
      ring
    have h₁ : |iter l (fun y => y * delta h f y) x - x * iter l (delta h f) x| ≤
        l.length * C := by
      cases l with
      | nil => simp [iter]
      | cons k m => exact ih hl (hf.delta hh)
    have h₂ := hf l rfl hl (x+h) ((abs_add_le _ _).trans (add_le_add hx hh))
    rw [iter,commute_iter,he,iter,commute_iter,iter_add,iter_translate,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    rw [show ∀ a b c : ℝ, a+b-c = a-c+b by intros; ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end SingleControl.Pulse.Difference
