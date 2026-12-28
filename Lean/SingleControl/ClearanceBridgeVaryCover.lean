module
public import SingleControl.ClearanceBridgeVaryContinuous
public import Mathlib.Topology.PartitionOfUnity

/-! # Finite choices of nearby fields with continuous shares of the unit time -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}

variable [CompactSpace A]

theorem cover (U : A → Set A) (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, i ∈ U i) :
    ∃ s : Finset A, ∀ i, ∃ j : s, i ∈ U j := by
  have hc : univ ⊆ ⋃ i, U i := fun i _ => mem_iUnion.mpr ⟨i,hu i⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s,?_⟩
  intro i
  obtain ⟨j,hj,hi⟩ := mem_iUnion₂.mp (hs (mem_univ i))
  exact ⟨⟨j,hj⟩,hi⟩

/-- Each target is compared through one Lipschitz field from a finite
reference set. No uniform Lipschitz hypothesis on the extensions is needed. -/
theorem Family.budgets (hF : Family F) (he : 0 < ε) :
    ∃ δ > 0, ∀ i, ∃ L ≥ 0, ∃ e > 0, gronwallBound 0 L e 1 < ε ∧
      ∀ j, (∀ x ∈ closure Ω, ‖velocity (F j) x - velocity (F i) x‖ < δ) →
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          ‖velocity (F j) x - velocity (F i) y‖ ≤ L * ‖x-y‖ + e := by
  classical
  choose L hL hl using fun i => velocity_lip (F i)
  have h (i : A) : ∃ e > 0, gronwallBound 0 (L i) e 1 < ε := by
    have ht := ((gronwallBound_continuous_ε 0 (L i) 1).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [gronwallBound_ε0_δ0] at ht
    exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds he))).exists
  choose e he' hsmall using h
  choose U hU hu hh using fun i => hF.near i (div_pos (he' i) (by norm_num : (0:ℝ) < 3))
  obtain ⟨s,hs⟩ := cover U hU hu
  let f (i : A) := e i / 3
  let J := insert (1:ℝ) (f '' (s : Set A))
  have hc : IsCompact J := (s.finite_toSet.image f).isCompact.insert _
  obtain ⟨δ,hd,hδ⟩ := hc.exists_isMinOn (Set.insert_nonempty _ _) continuous_id.continuousOn
  refine ⟨δ,?_,?_⟩
  · rcases hd with rfl|⟨i,_,rfl⟩
    · exact zero_lt_one
    exact div_pos (he' i) (by norm_num)
  intro i
  obtain ⟨⟨k,hk⟩,hi⟩ := hs i
  have hd' : δ ≤ e k / 3 := hδ (mem_insert_of_mem _ (mem_image_of_mem f hk))
  refine ⟨L k,hL k,e k,he' k,hsmall k,?_⟩
  intro j hj x hx y hy
  have ha := hh k i hi x hx
  have hb := hh k i hi y hy
  rw [norm_sub_rev] at hb
  apply (norm_sub_le_norm_sub_add_norm_sub _ (velocity (F i) x) _).trans
  linarith only [hd',ha,hb,hj x hx,hl k x hx y hy,
    norm_sub_le_norm_sub_add_norm_sub (velocity (F i) x) (velocity (F k) x) (velocity (F i) y),
    norm_sub_le_norm_sub_add_norm_sub (velocity (F k) x) (velocity (F k) y) (velocity (F i) y)]

theorem Family.shares [T2Space A] (hF : Family F) (he : 0 < ε) :
    ∃ s : Finset A, ∃ f : s → C(A,ℝ), (∀ j i, 0 ≤ f j i) ∧ (∀ i, ∑ j, f j i = 1) ∧
      ∀ i, ∃ L ≥ 0, ∃ e > 0, gronwallBound 0 L e 1 < ε ∧
        ∀ j, 0 < f j i → ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          ‖velocity (F j) x - velocity (F i) y‖ ≤ L * ‖x-y‖ + e := by
  obtain ⟨δ,hδ,hd⟩ := hF.budgets he
  choose U hU hu hh using fun i => hF.near i hδ
  obtain ⟨s,hs⟩ := cover U hU hu
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun j : s => U j.val) (fun j => hU j.val) (locallyFinite_of_finite _)
    (fun i _ => mem_iUnion.mpr (hs i))
  refine ⟨s,fun j => ρ j,ρ.nonneg,fun i => ?_,?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ i)
  intro i
  obtain ⟨L,hL,e,he,hb,h⟩ := hd i
  refine ⟨L,hL,e,he,hb,?_⟩
  intro j hj
  apply h j
  intro x hx
  rw [norm_sub_rev]
  exact hh _ _ (hρ j (subset_tsupport _ hj.ne')) x hx

end SingleControl.ClearanceBridge.Vary
