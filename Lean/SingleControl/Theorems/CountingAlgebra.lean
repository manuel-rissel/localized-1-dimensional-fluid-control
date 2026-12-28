module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Linarith

/-! # Two simultaneous quotient constraints and a positive diagonal -/

@[expose] public noncomputable section
namespace SingleControl.Counting

variable {ι V R : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup R] [Module ℝ R]

/-- A single functional detects every member of a finite list of nonzero
classes. The scalar used to perturb it avoids a finite set of roots. -/
theorem separate (d : ι → V) (hd : ∀ i, d i ≠ 0) (s : Finset ι) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ∀ i ∈ s, ℓ (d i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ℓ,hℓ⟩ := ih
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℝ (hd i)
    obtain ⟨t,ht⟩ := ((insert i s).image (fun j => -ℓ (d j) / g (d j))).exists_notMem
    refine ⟨ℓ + t • g,fun j hj he => ?_⟩
    change ℓ (d j) + t * g (d j) = 0 at he
    by_cases h : g (d j) = 0
    · have hji : j ≠ i := by rintro rfl; exact hg h
      exact hℓ j ((Finset.mem_insert.mp hj).resolve_left hji) (by simpa [h] using he)
    exact ht (Finset.mem_image.mpr ⟨j,hj,((eq_div_iff h).mpr (by linarith)).symm⟩)

/-- With more than twice as many pairs as quotient dimensions, sign
changes in the second list give a common null vector whose diagonal
mixed sum is nonzero. The mixed quotient itself may be infinite dimensional. -/
theorem signed_kernel [Fintype ι] [Module.Finite ℝ R]
    (u v : ι → R) (d : ι → V) (hd : ∀ i, d i ≠ 0)
    (hc : 2 * Module.finrank ℝ R < Fintype.card ι) :
    ∃ a σ : ι → ℝ, (∃ i, a i ≠ 0) ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∑ i, a i • u i = 0 ∧ ∑ i, (a i * σ i) • v i = 0 ∧
      ∑ i, (a i ^ 2 * σ i) • d i ≠ 0 := by
  obtain ⟨ℓ,hℓ⟩ := separate d hd Finset.univ
  let σ (i : ι) : ℝ := if 0 < ℓ (d i) then 1 else -1
  have hσ (i : ι) : 0 < σ i * ℓ (d i) := by
    unfold σ
    split
    · simpa only [one_mul]
    · simpa only [neg_one_mul,neg_pos] using
        (lt_of_le_of_ne (le_of_not_gt ‹¬0 < ℓ (d i)›) (hℓ i (Finset.mem_univ _)))
  have hn : ¬LinearIndependent ℝ (fun i => (u i,σ i • v i)) := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Module.finrank_prod,← two_mul] at h
    exact hc.not_ge h
  obtain ⟨a,ha,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hu := congrArg Prod.fst ha
  have hv := congrArg Prod.snd ha
  refine ⟨a,σ,⟨j,hj⟩,fun i => by unfold σ; split <;> simp,?_,?_,?_⟩
  · simpa only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero] using hu
  · simpa only [Prod.snd_sum,Prod.smul_snd,Prod.snd_zero,smul_smul] using hv
  intro he
  have hp : 0 < ∑ i, (a i)^2 * (σ i * ℓ (d i)) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hσ i).le)
      ⟨j,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hj) (hσ j)⟩
  have h := congrArg ℓ he
  simp only [map_sum,map_smul,smul_eq_mul,mul_assoc,map_zero] at h
  exact hp.ne' h

end SingleControl.Counting
