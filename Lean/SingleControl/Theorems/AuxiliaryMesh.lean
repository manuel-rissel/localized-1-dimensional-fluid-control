module

public import SingleControl.Theorems.AuxiliaryIntegral
public import SingleControl.Theorems.IncrementFamily
public import Planar.InteriorProof.ShortSteps

/-! # A force mesh containing any finite set of old jumps -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory UniformReturn Increments

variable {a b c T δ : ℝ} {N : Finset ℝ}

/-- Induction over positive-length intervals of a fine mesh. No open cell
contains an old jump time. -/
theorem mesh_induction (Q : ℝ → ℝ → Prop) (N : Finset ℝ) (hab : a < b) (hδ : 0 < δ)
    (join : ∀ s r t, Q s r → Q r t → Q s t)
    (step : ∀ s t, a ≤ s → s < t → t ≤ b → t-s < δ →
      (∀ r ∈ N, r ∉ Ioo s t) → Q s t) : Q a b := by
  induction N using Finset.induction_on generalizing a b with
  | empty =>
    suffices a = b ∨ Q a b from this.resolve_left hab.ne
    refine Planar.Interior.Passage.subdivide (fun s t => s = t ∨ Q s t)
      hab.le (fun _ _ => Or.inl rfl) ?_ hδ ?_
    · rintro s _ r _ t _ (rfl|h) k
      · exact k
      rcases k with rfl|k
      · exact Or.inr h
      exact Or.inr (join _ _ _ h k)
    exact fun s hs t ht h => Or.inr (step _ _ hs.1 ht.1 ht.2 h (by simp))
  | @insert r N _ ih =>
    by_cases hr : r ∈ Ioo a b
    · refine join _ r _ (ih hr.1 ?_) (ih hr.2 ?_)
      · intro s t hs hst ht hd hn
        refine step _ _ hs hst (ht.trans hr.2.le) hd ?_
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact fun h => (not_lt.mpr ht) h.2
        exact hn _ hu
      · intro s t hs hst ht hd hn
        refine step _ _ (hr.1.le.trans hs) hst ht hd ?_
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact fun h => (not_lt.mpr hs) h.1
        exact hn _ hu
    refine ih hab ?_
    intro s t hs hst ht hd hn
    refine step _ _ hs hst ht hd ?_
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact fun h => hr ⟨hs.trans_lt h.1,h.2.trans_le ht⟩
    exact hn _ hu

variable {X R J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace J]
  {P : Clock X R T} {g f : Response J X R}

theorem join_schedule (hf : Schedule P a b f) (hg : Schedule P b c g) :
    Schedule P a c (fun j q x => g j q (f j q x)) := by
  induction hg with
  | start h => exact hf.advance h
  | advance _ h ih => exact ih.advance h
  | add _ Z hz ih => exact ih.add Z hz

def node (N : Finset ℝ) (Z : ℝ → C(J,X)) (t : ℝ) : C(J,X) :=
  if t ∈ N then Z t else 0

/-- The trajectory is free between mesh points. At every right endpoint
we add the exact integral of the prescribed force and any old jump. -/
inductive Mesh (P : Clock X R T) (N : Finset ℝ) (δ : ℝ)
    (D : ℝ → X) (Z : ℝ → C(J,X)) : ℝ → ℝ → Response J X R → Prop
  | cell {s t : ℝ} (h : Window T s t) (hδ : t-s < δ) (hn : ∀ r ∈ N, r ∉ Ioo s t) :
      Mesh P N δ D Z s t (fun j q x => P.idle s t q x +
        ((∫ r in s..t, D r) + node N Z t j))
  | append {s r t : ℝ} {f g : Response J X R} :
      Mesh P N δ D Z s r f → Mesh P N δ D Z r t g →
      Mesh P N δ D Z s t (fun j q x => g j q (f j q x))

variable {D : ℝ → X} {Z : ℝ → C(J,X)}

theorem exists_mesh (P : Clock X R T) (N : Finset ℝ) (D : ℝ → X) (Z : ℝ → C(J,X))
    (h : Window T a b) (hδ : 0 < δ) : ∃ f, Mesh P N δ D Z a b f := by
  refine mesh_induction (fun s t => ∃ f, Mesh P N δ D Z s t f) N h.2.1 hδ ?_ ?_
  · rintro s r t ⟨_,hf⟩ ⟨_,hg⟩
    exact ⟨_,hf.append hg⟩
  exact fun _ _ hs hst ht hd hn =>
    ⟨_,.cell ⟨h.1.trans hs,hst,ht.trans h.2.2⟩ hd hn⟩

theorem Mesh.window (hm : Mesh P N δ D Z a b f) : Window T a b := by
  induction hm with
  | cell h _ _ => exact h
  | append _ _ h k => exact ⟨h.1,h.2.1.trans k.2.1,k.2.2⟩

theorem Mesh.schedule [CompleteSpace X] (hm : Mesh P N δ D Z a b f) (hc : Continuous D)
    (hd : ∀ r ∈ Icc a b, D r ∈ space P)
    (hz : ∀ t ∈ N, ∀ j, Z t j ∈ space P) : Schedule P a b f := by
  induction hm with
  | @cell s t h _ _ =>
    let A : C(J,X) := ContinuousMap.const J (∫ r in s..t, D r) + node N Z t
    refine (Schedule.start h).add A (fun j => (space P).add_mem ?_ ?_)
    · change (∫ r in s..t, D r) ∈ space P
      rw [intervalIntegral.integral_of_le h.2.1.le, ← integral_Icc_eq_integral_Ioc]
      exact integral_mem (closed_space P) hc hd
    · by_cases ht : t ∈ N
      · simpa [node,ht] using hz t ht j
      simp only [node,ite_eq_right ht,ContinuousMap.zero_apply]
      exact (space P).zero_mem
  | append h k ih ik =>
    exact join_schedule (ih fun _ hr => hd _ ⟨hr.1,hr.2.trans k.window.2.1.le⟩)
      (ik fun _ hr => hd _ ⟨h.window.2.1.le.trans hr.1,hr.2⟩)

theorem mesh_schedule [CompleteSpace X] (h : Window T a b) (hδ : 0 < δ)
    (hc : Continuous D) (hd : ∀ r ∈ Icc a b, D r ∈ space P)
    (hz : ∀ t ∈ N, ∀ j, Z t j ∈ space P) :
    ∃ f, Mesh P N δ D Z a b f ∧ Schedule P a b f := by
  obtain ⟨f,hf⟩ := exists_mesh P N D Z h hδ
  exact ⟨f,hf,hf.schedule hc hd hz⟩

end SingleControl.Theorems.Auxiliary
