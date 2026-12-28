module
public import SingleControl.Theorems.IncrementSignals

/-! # A pulse at the left endpoint, including simultaneous initial increments -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}

/-- The free motion is a process with stability uniform over all subintervals. -/
structure Evolution (P : Clock X R T) : Prop where
  split : ∀ {a s b}, Window T a s → Window T s b → ∀ q x,
    P.idle a b q x = P.idle s b q (P.idle a s q x)
  stable : ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {a b}, Window T a b →
    ∀ q x y, ‖x‖ ≤ M → dist x y < δ → dist (P.idle a b q x) (P.idle a b q y) < ε

variable [NormedSpace ℝ X] [CompactSpace J] {g : Response J X R}

theorem initial (hp : Evolution P) (hab : Window T a b) (hK : IsCompact K)
    (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) :
    Attain P a b K (fun j q x => P.idle a b q (x + Z j)) := by
  intro ε he
  let D := (fun p : X × X => p.1 + p.2) '' (K ×ˢ range Z)
  have hD : IsCompact D :=
    (hK.prod (isCompact_range Z.continuous)).image (continuous_fst.add continuous_snd)
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨δ,hδ,hc⟩ := hp.stable (1+M) ε he
  obtain ⟨d,hd,hshort⟩ := P.short D hD _ (lt_min zero_lt_one (half_pos hδ))
  obtain ⟨e,he',hpulse⟩ := translation P hK Z hz (half_pos hδ)
  obtain ⟨s,has,ht⟩ := exists_between (lt_min hab.2.1 (lt_add_of_pos_right a (lt_min hd he')))
  obtain ⟨hsb,hs⟩ := lt_min_iff.mp ht
  have hs' := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hs)
  have h₁ : Window T a s := ⟨hab.1,has,hsb.le.trans hab.2.2⟩
  have h₂ : Window T s b := ⟨hab.1.trans has.le,hsb,hab.2.2⟩
  obtain ⟨v,hv,hv'⟩ := hpulse a s h₁ hs'.2
  refine ⟨_,hv.step h₂ (P.free h₂) (0 : C(J,ℝ)),fun j q x hx => ?_⟩
  have hmem : x + Z j ∈ D := ⟨(x,Z j),⟨hx,mem_range_self j⟩,rfl⟩
  have hfree := lt_min_iff.mp (hshort a s h₁ hs'.1 q _ hmem)
  change dist (P.idle s b q (v j q x)) (P.idle a b q (x + Z j)) < ε
  rw [hp.split h₁ h₂,dist_comm]
  apply hc h₂ q
  · refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hM _ hmem))
    rw [← dist_eq_norm]
    exact hfree.1.le
  · exact (dist_triangle _ (x + Z j) _).trans_lt
      ((add_lt_add hfree.2 ((dist_comm _ _).trans_lt (hv' j q x hx))).trans_eq (add_halves δ))

theorem Schedule.initial_attain (h : Schedule P a b g) (hp : Evolution P)
    (hK : IsCompact K) (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) :
    Attain P a b K (fun j q x => g j q (x + Z j)) := by
  induction h with
  | start hab => exact initial hp hab hK Z hz
  | advance _ hbc ih => exact ih.free hK hbc
  | add _ Y hy ih => exact ih.family hK Y hy

theorem Schedule.initial_signals {ι : Type}
    {E : ℝ → ℝ → (ι → ℝ → ℝ) → R → X → X → Prop} (h : Schedule P a b g)
    (hp : Evolution P) (hs : Implements P E) (hK : IsCompact K) (Z : C(J,X))
    (hz : ∀ j, Z j ∈ space P) (he : 0 < ε) :
    ∃ u, Controls a b u ∧ ∀ j q, ∀ x ∈ K, ∃ y,
      E a b (u j) q x y ∧ dist y (g j q (x + Z j)) < ε := by
  obtain ⟨v,hv,hclose⟩ := h.initial_attain hp hK Z hz ε he
  obtain ⟨u,hu,hf⟩ := hv.signals hs
  exact ⟨_,hu,fun j q x hx => ⟨_,hf j q x,hclose j q x hx⟩⟩

end SingleControl.Theorems.Increments
