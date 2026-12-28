module
public import SingleControl.Motions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coarse transition areas of an approximate permutation -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Equiv

variable {X I : Type} [MeasurableSpace X] {μ : Measure X}
    {A : Set (X → X)} {q : ℕ} {c : X → Option (I × Fin q)}
    {P : Perm (I × Fin q)} {v : ℝ}

def transition (a b : X → Option I) (i j : I) : Set X :=
  {x | a x = some i ∧ b x = some j}

/-- The label of the parent square, with none off the array. -/
def coarse (c : X → Option (I × Fin q)) (x : X) : Option I := (c x).map Prod.fst

structure EqualSlots (μ : Measure X) (v : ℝ) (c : X → Option (I × Fin q)) : Prop where
  meas : ∀ p, MeasurableSet {x | c x = some p}
  area : ∀ p, μ.real {x | c x = some p} = v/q

variable [IsFiniteMeasure μ]

theorem equal_area [DecidableEq I] (h : EqualSlots μ v c) (P : Perm (I × Fin q)) (i j : I) :
    μ.real (transition (coarse c) (coarse (fun x => (c x).map P)) i j) =
      v * ((count P i j:ℝ) / q) := by
  classical
  let S := {k : Fin q // (P (i,k)).1 = j}
  let Q (k : S) := {x | c x = some (i,k.val)}
  have he : transition (coarse c) (coarse (fun x => (c x).map P)) i j =
      ⋃ k ∈ (Finset.univ : Finset S), Q k := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      cases hc : c x with
      | none => simp [coarse,hc] at hx
      | some p =>
        obtain ⟨i',k⟩ := p
        simp only [coarse,hc,Option.map_some,Option.some.injEq] at hx hy
        subst i'
        exact mem_iUnion₂.mpr ⟨⟨k,hy⟩,Finset.mem_univ _,hc⟩
    · intro hx
      obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hx
      change c x = some (i,k.val) at hk
      simp [transition,coarse,hk,k.property]
  have hd : (↑(Finset.univ : Finset S) : Set S).PairwiseDisjoint Q := by
    intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro x hx hy
    have e : some (i,a.val) = some (i,b.val) := Eq.trans (Eq.symm hx) hy
    exact hab (Subtype.ext (congrArg Prod.snd (Option.some.inj e)))
  rw [he, measureReal_biUnion_finset hd (fun k _ => h.meas _)]
  simp only [Q,h.area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (count P i j:ℝ) * (v/q) = _
  ring

theorem transition_error {a b d : X → Option I} {E : Set X}
    (he : ∀ x ∉ E, b x = d x) (i j : I) :
    |μ.real (transition a b i j) - μ.real (transition a d i j)| ≤ μ.real E := by
  have h {b d : X → Option I} (g : ∀ x ∉ E, b x = d x) :
      μ.real (transition a b i j) ≤ μ.real (transition a d i j) + μ.real E := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro x ⟨ha,hb⟩
    by_cases hx : x ∈ E
    · exact Or.inr hx
    exact Or.inl ⟨ha,(g x hx).symm.trans hb⟩
  exact abs_le.mpr ⟨by linarith [h (fun x hx => (he x hx).symm)],by linarith [h he]⟩

theorem Motion.transitions [DecidableEq I] (hm : Motion μ A c P)
    (hs : EqualSlots μ v c) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, MeasurePreserving f μ μ ∧
      ∀ i j, |μ.real (transition (coarse c) (coarse c ∘ f) i j) -
        v * ((count P i j:ℝ) / q)| < ε := by
  obtain ⟨f,hf,hf',E,_,hE,hc⟩ := hm ε he
  refine ⟨f,hf,hf',fun i j => ?_⟩
  rw [← equal_area hs P i j]
  exact lt_of_le_of_lt (transition_error
    (fun x hx => congrArg (Option.map Prod.fst) (hc x hx)) i j) hE

end SingleControl.Grid
