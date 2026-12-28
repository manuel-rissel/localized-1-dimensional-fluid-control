module
public import SingleControl.DiskMixed
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Two disjoint finite lists of correcting annuli

A nonmeagre set admits a dense subfamily in an open ball on which the
same finite lists suffice for the left and right corrections. Taking
closures after forming pairs avoids continuity of the choice of bases.
-/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric
open LocalizedBoundary.Spatial Planar.Interior Shifts
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V] {z : ℕ → V}
  {R r : ℕ → ℝ}

/-- Statement (ii) at a single centre, with the quotient as codomain. -/
def Tail (z : ℕ → V) : Prop :=
  ∃ N : ℕ, FiniteDimensional ℝ (Submodule.span ℝ (z '' Ici N))

theorem Tail.finite_list (hz : Tail z) (N : ℕ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, N ≤ i) ∧
      ∀ᶠ i in atTop, z i ∈ Submodule.span ℝ (z '' (s : Set ℕ)) := by
  obtain ⟨k,hk⟩ := hz
  let a := max N k
  have hh : Submodule.span ℝ (z '' Ici a) ≤ Submodule.span ℝ (z '' Ici k) :=
    Submodule.span_mono (image_mono (Ici_subset_Ici.mpr (le_max_right N k)))
  let : FiniteDimensional ℝ (Submodule.span ℝ (z '' Ici a)) :=
    Module.Finite.of_injective (Submodule.inclusion hh) (Submodule.inclusion_injective hh)
  obtain ⟨t,ht,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (z '' Ici a)
  obtain ⟨s,hs,hfin,hs'⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  refine ⟨hfin.toFinset,fun i hi => (le_max_left N k).trans (hs (hfin.mem_toFinset.mp hi)),?_⟩
  rw [hfin.coe_toFinset,hs',he]
  filter_upwards [eventually_ge_atTop a] with i hi using Submodule.subset_span ⟨i,hi,rfl⟩

theorem Tail.subsequence (hz : Tail z) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    Tail (z ∘ g) := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop k))
  have hh : Submodule.span ℝ ((z ∘ g) '' Ici N) ≤ Submodule.span ℝ (z '' Ici k) := by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨g i,hN i hi,rfl⟩
  exact ⟨N,Module.Finite.of_injective (Submodule.inclusion hh)
    (Submodule.inclusion_injective hh)⟩

theorem separated (hR : Tendsto R atTop (𝓝 0)) (hr : ∀ n, 0 < r n)
    (hrR : ∀ n, r n < R n) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → R (g j) < r (g i) := by
  choose step hstep using fun n => ((eventually_gt_atTop n).and
    (hR.eventually (gt_mem_nhds (hr n)))).exists
  let g (n : ℕ) : ℕ := Nat.rec 0 (fun _ i => step i) n
  have hg : StrictMono g := strictMono_nat_of_lt_succ (fun i => (hstep (g i)).1)
  have h : StrictAnti (R ∘ g) :=
    strictAnti_nat_of_succ_lt (fun i => lt_trans (hstep (g i)).2 (hrR _))
  exact ⟨g,hg,fun i j hij => lt_of_le_of_lt (h.antitone (Nat.succ_le_of_lt hij))
    (hstep (g i)).2⟩

theorem Tail.twins (hz : Tail z) (N : ℕ) :
    ∃ s t : Finset ℕ, Disjoint s t ∧ (∀ i ∈ s ∪ t, N ≤ i) ∧
      ∀ᶠ n in atTop, z n ∈ Submodule.span ℝ (z '' (s : Set ℕ)) ∧
        z n ∈ Submodule.span ℝ (z '' (t : Set ℕ)) := by
  obtain ⟨s,hs,he⟩ := hz.finite_list N
  obtain ⟨t,ht,hf⟩ := hz.finite_list (max N (s.sup id + 1))
  refine ⟨s,t,Finset.disjoint_left.mpr ?_,?_,he.and hf⟩
  · intro i hi hi'
    have h₁ : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact (Nat.not_succ_le_self _ ((le_max_right _ _).trans ((ht i hi').trans h₁)))
  intro i hi
  exact (Finset.mem_union.mp hi).elim (hs i) fun h => (le_max_left _ _).trans (ht i h)

/-- Countable selection with all centres in a common open chart.
The chosen set can be merely dense on the patch. -/
theorem twin_span {O : Set Plane} {Z : Plane → ℕ → V} {safe : Plane → ℕ → Prop}
    (h : ¬IsMeagre {y ∈ O | Tail (Z y)})
    (hsafe : ∀ y ∈ O, ∀ᶠ i in atTop, safe y i) :
    ∃ (s t : Finset ℕ) (N : ℕ) (U : Set Plane), Disjoint s t ∧
      (O ∩ interior (closure U)).Nonempty ∧
      ∀ y ∈ U, (∀ i ∈ s ∪ t, safe y i) ∧
        ∀ i ≥ N, Z y i ∈ Submodule.span ℝ (Z y '' (s : Set ℕ)) ∧
          Z y i ∈ Submodule.span ℝ (Z y '' (t : Set ℕ)) := by
  let A (s t : Finset ℕ) (N : ℕ) := {y ∈ O | Disjoint s t ∧ (∀ i ∈ s ∪ t, safe y i) ∧
    ∀ i ≥ N, Z y i ∈ Submodule.span ℝ (Z y '' (s : Set ℕ)) ∧
      Z y i ∈ Submodule.span ℝ (Z y '' (t : Set ℕ))}
  have incl : {y ∈ O | Tail (Z y)} ⊆ ⋃ s, ⋃ t, ⋃ N, A s t N := by
    rintro y ⟨hy,hz⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hsafe y hy)
    obtain ⟨s,t,hst,hk',he⟩ := hz.twins k
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,mem_iUnion.mpr
      ⟨N,hy,hst,fun i hi => hk i (hk' i hi),hN⟩⟩⟩
  have he : ∃ s t N, ¬ IsNowhereDense (A s t N) := by
    by_contra! hn
    exact h ((isMeagre_iUnion fun s => isMeagre_iUnion fun t =>
      isMeagre_iUnion fun N => (hn s t N).isMeagre).mono incl)
  obtain ⟨s,t,N,hN⟩ := he
  obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr hN
  obtain ⟨y,hy,hu⟩ := mem_closure_iff.mp (interior_subset hp) _ isOpen_interior hp
  exact ⟨s,t,N,A s t N,hu.2.1,⟨y,hu.1,hy⟩,fun _ h' => h'.2.2⟩

end SingleControl.InteriorBridge.Scales
