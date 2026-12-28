module
public import SingleControl.Swaps
import Mathlib.Tactic.Linarith

/-! # Failure area of a sequence of interchanges -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Equiv

variable {X I : Type} [MeasurableSpace X] {μ : Measure X}
    {A : Set (X → X)} {c : X → Option I} {P Q : Perm I}

/-- The points outside the chosen squares have label none. -/
def Motion (μ : Measure X) (A : Set (X → X)) (c : X → Option I) (P : Perm I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f ∈ A, MeasurePreserving f μ μ ∧
    ∃ E : Set X, MeasurableSet E ∧ μ.real E < ε ∧
      ∀ x ∉ E, c (f x) = (c x).map P

theorem Motion.one (h : id ∈ A) : Motion μ A c 1 := by
  intro ε he
  refine ⟨id,h,MeasurePreserving.id μ,∅,MeasurableSet.empty,by simpa using he,?_⟩
  intro x _
  cases hx : c x <;> simp [hx]

theorem Motion.mul (h : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hp : Motion μ A c P) (hq : Motion μ A c Q) : Motion μ A c (P*Q) := by
  intro ε he
  obtain ⟨f,hf,hf',E,hm,hE,hc⟩ := hp _ (half_pos he)
  obtain ⟨g,hg,hg',D,hd,hD,hd'⟩ := hq _ (half_pos he)
  refine ⟨f ∘ g,h f hf g hg,hf'.comp hg',D ∪ g ⁻¹' E,hd.union (hm.preimage hg'.measurable),?_,?_⟩
  · apply (measureReal_union_le _ _).trans_lt
    have : μ.real (g ⁻¹' E) = μ.real E :=
      congrArg ENNReal.toReal (hg'.measure_preimage hm.nullMeasurableSet)
    linarith
  · intro x hx
    rw [Function.comp_apply,hc _ (fun h' => hx (Or.inr h')),hd' _ (fun h' => hx (Or.inl h')),
      Option.map_map]
    rfl

theorem Routed.motion [DecidableEq I] {R : I → I → Prop} (hr : Routed R P)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hs : ∀ i j, R i j → Motion μ A c (swap i j)) : Motion μ A c P := by
  obtain ⟨L,hL,rfl⟩ := hr
  induction L with
  | nil => exact Motion.one hi
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (hs _ _ (hL a List.mem_cons_self)).mul hm
      (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)))

end SingleControl.Grid
