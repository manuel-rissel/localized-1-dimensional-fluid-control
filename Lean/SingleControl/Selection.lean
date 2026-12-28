module

public import SingleControl.Rigidity

/-!
# Selecting finitely many probes for an arbitrary family

Shrink the band one pair of branches at a time. A single test separates
a pair uniformly on an open subinterval, or the entire family agrees
everywhere. Previously obtained separations persist under shrinking.
-/

@[expose] public noncomputable section
namespace SingleControl.Packet
open Set Filter
open scoped Topology

variable {J P E : Type} [NormedAddCommGroup E] {B : Set ℝ}
  {V : P → J → ℝ → E}

/-- Full agreement, or a single witness to disagreement on the whole band. -/
def Decided (V : P → J → ℝ → E) (L : Finset P) (U : Set ℝ) (i j : J) : Prop :=
  (∀ v, EqOn (V v i) (V v j) U) ∨ ∃ v ∈ L, ∀ t ∈ U, V v i t ≠ V v j t

omit [NormedAddCommGroup E] in
theorem Decided.mono {L M : Finset P} {U : Set ℝ} {i j : J}
    (h : Decided V L B i j) (hL : L ⊆ M) (hU : U ⊆ B) : Decided V M U i j := by
  rcases h with h|⟨v,hv,h⟩
  · exact .inl fun v => (h v).mono hU
  · exact .inr ⟨v,hL hv,fun t ht => h t (hU ht)⟩

/-- The index type of the probes may be infinite, even uncountable. -/
theorem select (hb : IsOpen B) (hne : B.Nonempty) (hc : ∀ v j, ContinuousOn (V v j) B)
    (F : Finset (J × J)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ B ∧ ∃ L : Finset P, L.card ≤ F.card ∧
      ∀ ij ∈ F, Decided V L (Ioo a b) ij.1 ij.2 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      obtain ⟨x,hx⟩ := hne
      obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hb.mem_nhds hx)
      exact ⟨a,b,hab.1.trans hab.2,hsub,∅,by simp,by simp⟩
  | @insert ij F hnot ih =>
      obtain ⟨a,b,hab,hsub,L,hL,hD⟩ := ih
      by_cases he : ∀ v, EqOn (V v ij.1) (V v ij.2) (Ioo a b)
      · refine ⟨a,b,hab,hsub,L,by rw [Finset.card_insert_of_notMem hnot]; omega,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact .inl he
        · exact hD k hk
      · obtain ⟨v,hv⟩ := not_forall.mp he
        obtain ⟨x,hx,hne'⟩ := show ∃ x ∈ Ioo a b, V v ij.1 x ≠ V v ij.2 x from by
          by_contra! h
          exact hv fun _ ht => h _ ht
        have hN := isOpen_Ioo.mem_nhds hx
        have hB := mem_of_superset hN hsub
        have hc' := ((hc v ij.1).continuousAt hB).sub ((hc v ij.2).continuousAt hB)
        have hd := hc'.eventually_ne (sub_ne_zero.mpr hne')
        obtain ⟨c,d,hcd,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hN hd)
        have hs := hi.trans inter_subset_left
        refine ⟨c,d,hcd.1.trans hcd.2,hs.trans hsub,insert v L,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hnot]
          exact (Finset.card_insert_le v L).trans (Nat.succ_le_succ hL)
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact .inr ⟨v,Finset.mem_insert_self v L,fun _ ht => sub_ne_zero.mp (hi ht).2⟩
        · exact (hD _ hk).mono (Finset.subset_insert _ _) hs

omit [NormedAddCommGroup E] in
/-- Agreement with the chosen finite list at just one height forces
agreement for every further probe throughout the selected band. -/
theorem Decided.complete {L : Finset P} {i j : J} (h : Decided V L B i j)
    {t : ℝ} (ht : t ∈ B) (he : ∀ v ∈ L, V v i t = V v j t) :
    ∀ v, EqOn (V v i) (V v j) B := by
  rcases h with h|⟨v,hv,h⟩
  · exact h
  · exact False.elim (h t ht (he _ hv))

/-- The weight equalities and the full probe tuples can be decided at
once. Including the separate normal-velocity test does not change the
quadratic upper bound for the number of *additional* probes. -/
theorem stable [Fintype J] (hb : IsOpen B) (hne : B.Nonempty)
    {w : J → ℝ → ℝ} (hw : ∀ j, ContinuousOn (w j) B)
    {X : J → ℝ → E} (hX : ∀ j, ContinuousOn (X j) B)
    (hc : ∀ v j, ContinuousOn (V v j) B) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ B ∧ ∃ L : Finset P, L.card ≤ Fintype.card J ^ 2 ∧
      ∀ i j : J, (EqOn (w i) (w j) (Ioo a b) ∨ ∀ s ∈ Ioo a b, w i s ≠ w j s) ∧
        (EqOn (X i) (X j) (Ioo a b) ∨ ∀ s ∈ Ioo a b, X i s ≠ X j s) ∧
        Decided V L (Ioo a b) i j := by
  let F : Finset (J × J) := Finset.univ
  obtain ⟨c,d,hcd,hs,_,_,hw'⟩ := select (V := fun _ : Unit => w) hb hne (fun _ => hw) F
  obtain ⟨e,f,hef,hi,_,_,hX'⟩ := select (V := fun _ : Unit => X) isOpen_Ioo
    (nonempty_Ioo.mpr hcd) (fun _ j => (hX j).mono hs) F
  obtain ⟨a,b,hab,hj,L,hL,hD⟩ := select (V := V) isOpen_Ioo (nonempty_Ioo.mpr hef)
    (fun v j => (hc v j).mono (hi.trans hs)) F
  refine ⟨a,b,hab,hj.trans (hi.trans hs),L,by simpa [F,pow_two] using hL,?_⟩
  intro i j
  have hmem : (i,j) ∈ F := Finset.mem_univ _
  refine ⟨?_,?_,hD _ hmem⟩
  · rcases hw' _ hmem with he|⟨_,_,hne⟩
    · exact .inl ((he ()).mono (hj.trans hi))
    · exact .inr fun s h => hne s (hi (hj h))
  · rcases hX' _ hmem with he|⟨_,_,hne⟩
    · exact .inl ((he ()).mono hj)
    · exact .inr fun s h => hne s (hj h)

end SingleControl.Packet
