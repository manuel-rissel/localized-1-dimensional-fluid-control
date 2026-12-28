module
public import SingleControl.Grid
public import Mathlib.Logic.Equiv.Fintype

/-! # From integer quotas to an actual permutation of subsquares -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open Set Fintype

variable {I : Type} [Fintype I] {q : ℕ}

private theorem extend {S X : Type} [Fintype X] (a b : S ↪ X) :
    ∃ P : Equiv.Perm X, ∀ s, P (a s) = b s := by
  classical
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  let e := ea.symm.trans eb
  refine ⟨e.extendSubtype,fun s => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (mem_range_self s)]
  change (eb (ea.symm (ea s))).val = b s
  rw [ea.symm_apply_apply]
  rfl

abbrev Slots (A : I → I → ℕ) := Σ i, Σ j, Fin (A i j)

private theorem place (A : I → I → ℕ) (h : ∀ i, (∑ j, A i j) ≤ q) :
    ∃ a : Slots A ↪ I × Fin q, ∀ s, (a s).1 = s.1 := by
  classical
  have hsize (i) : Fintype.card (Σ j, Fin (A i j)) ≤ Fintype.card (Fin q) := by
    simpa [Fintype.card_sigma] using h i
  let r (i) := (Function.Embedding.nonempty_of_card_le (hsize i)).some
  let e := Function.Embedding.sigmaMap (β' := fun _ : I => Fin q)
    (Function.Embedding.refl I) r
  exact ⟨e.trans (Equiv.sigmaEquivProd I (Fin q)).toEmbedding,fun s => rfl⟩

private def flip (A : I → I → ℕ) : Slots A ≃ Slots (fun i j => A j i) where
  toFun s := ⟨s.2.1,s.1,s.2.2⟩
  invFun s := ⟨s.2.1,s.1,s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq I]

def count (P : Equiv.Perm (I × Fin q)) (i j : I) :=
  Fintype.card {k : Fin q // (P (i,k)).1 = j}

theorem count_sum (P : Equiv.Perm (I × Fin q)) (i : I) : ∑ j, count P i j = q := by
  simp only [count,Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Pair remaining slots by extending the equivalence on allocated subsets. -/
theorem route (A : I → I → ℕ) (hr : ∀ i, (∑ j, A i j) ≤ q)
    (hc : ∀ j, (∑ i, A i j) ≤ q) :
    ∃ P : Equiv.Perm (I × Fin q), ∀ i j, A i j ≤ count P i j := by
  obtain ⟨a,ha⟩ := place A hr
  obtain ⟨b,hb⟩ := place (fun i j => A j i) hc
  obtain ⟨P,hP⟩ := extend a ((flip A).toEmbedding.trans b)
  refine ⟨P,fun i j => ?_⟩
  let g (k : Fin (A i j)) : Slots A := ⟨i,j,k⟩
  have hp (k) : (P (i,(a (g k)).2)).1 = j := by
    have he : (i,(a (g k)).2) = a (g k) := Prod.ext (ha (g k)).symm rfl
    rw [he,hP]
    exact hb _
  let f : Fin (A i j) → {k : Fin q // (P (i,k)).1 = j} :=
    fun k => ⟨(a (g k)).2,hp k⟩
  have hf : Function.Injective f := by
    intro k l he
    have he' : a (g k) = a (g l) :=
      Prod.ext ((ha (g k)).trans (ha (g l)).symm) (congrArg Subtype.val he)
    have ht : Function.Injective (g : Fin (A i j) → Slots A) :=
      (sigma_mk_injective (β := fun i => Σ j, Fin (A i j)) (i := i)).comp
        (sigma_mk_injective (β := fun j => Fin (A i j)) (i := j))
    exact ht (a.injective he')
  exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective _ hf)

end SingleControl.Grid
