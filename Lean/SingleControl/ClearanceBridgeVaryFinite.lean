module
public import SingleControl.ClearanceBridgeVaryStep

/-! # Concatenating a finite partition of the normalized travel time -/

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

variable [CompactSpace A] [T2Space A] {s : Finset A} {f : s → C(A,ℝ)}
  {L e : A → ℝ}

theorem partition (hY : ProfileLift p Y) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F)
    (hn : ∀ j i, 0 ≤ f j i) (hs : ∀ i, ∑ j, f j i = 1)
    (hL : ∀ i, 0 ≤ L i) (he : ∀ i, 0 < e i)
    (hclear : ∀ i x, (i,x) ∈ D → ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
      dist z (phase (F i) hY t x) ≤ gronwallBound 0 (L i) (e i) 1 → z ∉ inlet c)
    (h : ∀ i j, 0 < f j i → ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖velocity (F j) x - velocity (F i) y‖ ≤ L i * ‖x-y‖ + e i)
    (P : Finset s) :
    ∃ U : A → Plane → Plane, Act dom p Y I D U ∧ Continuous (advance U) ∧
      ∀ i x, (i,x) ∈ D → U i x ∈ closure Ω ∧
        dist (U i x) (phase (F i) hY (∑ j ∈ P, f j i) x) ≤
          gronwallBound 0 (L i) (e i) (∑ j ∈ P, f j i) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨_,Act.identity dom p Y I D,continuous_id,fun i x hx => ⟨hi i x hx,?_⟩⟩
    simp only [Finset.sum_empty,id_eq,start,dist_self,gronwallBound_x0,le_refl]
  | @insert j P hj ih =>
    obtain ⟨U,hU,hu,hu'⟩ := ih
    have ht (i) : (∑ k ∈ P, f k i) + f j i ≤ 1 := by
      rw [add_comm,← Finset.sum_insert (f := fun k => f k i) hj,← hs i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => hn k i)
    have hh (i x) (hx : (i,x) ∈ D) :=
      step hY (Finset.sum_nonneg (fun k _ => hn k i)) (hn j i) (ht i)
        (hi i x hx) (hu' i x hx).1 (hp i x hx) (hL i) (he i) (hclear i x hx)
        (h i j) (hu' i x hx).2
    have ha : Act dom p Y I (advance U '' D) (fun i => phase (F j) hY (f j i)) := by
      refine phase_act (g := F j) hY (hc.image hu) ?_ (f j).continuous (hn j) ?_
      · rintro i x ⟨⟨k,y⟩,hy,hh'⟩
        change (k,U k y) = (i,x) at hh'
        cases hh'
        exact (hu' i y hy).1
      rintro i x ⟨⟨k,y⟩,hy,hh'⟩
      change (k,U k y) = (i,x) at hh'
      cases hh'
      exact (hh i y hy).1
    refine ⟨_,hU.comp ha,?_,?_⟩
    · exact continuous_fst.prodMk ((phase_continuous (F j) hY).comp
        (((f j).continuous.comp continuous_fst).prodMk hu.snd))
    intro i x hx
    rw [Finset.sum_insert hj,add_comm]
    exact ⟨phase_valid hY (hu' i x hx).1 (hn j i)
      (fun r hr => (hh i x hx).1 r (Ico_subset_Icc_self hr)),(hh i x hx).2⟩

theorem Family.approximate (hY : ProfileLift p Y) (hF : Family F) (hc : IsCompact D)
    (hi : ∀ i x, (i,x) ∈ D → x ∈ closure Ω) (hp : Avoid hY D F) (hδ : 0 < δ) :
    ∃ U : A → Plane → Plane, Act dom p Y I D U ∧
      ∀ i x, (i,x) ∈ D → dist (U i x) (phase (F i) hY 1 x) ≤ δ := by
  obtain ⟨r,hr,hs⟩ := hF.clearance hY hc hi hp
  obtain ⟨s,f,hn,hf,h⟩ := hF.shares (lt_min hr hδ)
  choose L hL e he hbudget hb using h
  have hclear (i x) (hx : (i,x) ∈ D) t (ht : t ∈ Icc (0:ℝ) 1) z
      (hz : dist z (phase (F i) hY t x) ≤ gronwallBound 0 (L i) (e i) 1) : z ∉ inlet c :=
    hs i x hx t ht z (hz.trans_lt (lt_min_iff.mp (hbudget i)).1)
  obtain ⟨U,hU,_,hw⟩ := partition hY hc hi hp hn hf hL he hclear hb Finset.univ
  refine ⟨U,hU,?_⟩
  intro i x hx
  have hv := (hw i x hx).2
  rw [hf i] at hv
  exact hv.trans (lt_min_iff.mp (hbudget i)).2.le

end SingleControl.ClearanceBridge.Vary
