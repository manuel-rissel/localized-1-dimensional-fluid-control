module
public import SingleControl.Rounding
public import Mathlib.GroupTheory.Perm.Sign

/-! # Permutations assembled from adjacent interchanges -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open Equiv Equiv.Perm Relation

variable {X : Type} [DecidableEq X] {R : X → X → Prop} {P Q : Perm X}

/-- The head of the list acts last on the source squares. -/
def Routed (R : X → X → Prop) (P : Perm X) : Prop :=
  ∃ L : List (X × X), (∀ p ∈ L, R p.1 p.2) ∧ (L.map fun p => swap p.1 p.2).prod = P

theorem Routed.one : Routed R 1 := ⟨[],by simp,by simp⟩

theorem Routed.edge {i j : X} (h : R i j) : Routed R (swap i j) :=
  ⟨[(i,j)],by simpa using h,by simp⟩

theorem Routed.mul (h : Routed R P) (g : Routed R Q) : Routed R (P*Q) := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := g
  exact ⟨L ++ M,fun p hp => (List.mem_append.mp hp).elim (hL p) (hM p),by simp⟩

theorem path_swap {i j : X} (h : ReflTransGen R i j) : Routed R (swap i j) := by
  induction h with
  | refl => rw [swap_self]; exact Routed.one
  | @tail j k _ hjk ih =>
    by_cases hij : i = j
    · subst j
      exact Routed.edge hjk
    by_cases hik : i = k
    · subst k
      rw [swap_self]; exact Routed.one
    have h := Routed.edge hjk
    rw [swap_comm, ← swap_mul_swap_mul_swap hij hik]
    exact (h.mul ih).mul h

theorem decompose [Finite X] (h : ∀ i j, ReflTransGen R i j) (σ : Perm X) :
    Routed R σ :=
  σ.swap_induction_on Routed.one (fun _ i j _ ih => (path_swap (h i j)).mul ih)

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → I → ℝ}

theorem refine_grid (h : Stochastic B) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ R : (I × Fin (N^2)) → (I × Fin (N^2)) → Prop,
      (∀ i j, ReflTransGen R i j) → ∃ P : Perm (I × Fin (N^2)), Routed R P ∧
        ∀ i j, |(count P i j : ℝ) / (N^2 : ℕ) - B i j| < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card I:ℝ)/ε)
  have hpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hn : 0 < N := by exact_mod_cast hpos
  refine ⟨N,hn,fun R hr => ?_⟩
  obtain ⟨P,hp⟩ := rounded h (pow_pos hn 2)
  refine ⟨P,decompose hr P,fun i j => (hp i j).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact ((div_lt_iff₀ he).mp hN).trans_le (by
    gcongr
    exact Nat.le_self_pow (by decide) N)

end SingleControl.Grid
