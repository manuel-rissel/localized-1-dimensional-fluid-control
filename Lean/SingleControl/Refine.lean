module
public import SingleControl.Transition
import Mathlib.Tactic.Linarith

/-! # Area approximation for equal coarse cells -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Equiv Relation

variable {X I : Type} [MeasurableSpace X] [DecidableEq I] [Fintype I]
    {μ : Measure X} {A : Set (X → X)} {a : X → Option I}
    {v : ℝ} {B : I → I → ℝ}

/-- The geometric inputs only concern individual neighbours. -/
def Refinements (μ : Measure X) (A : Set (X → X)) (v : ℝ) (a : X → Option I) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ c : X → Option (I × Fin (N^2)), coarse c = a ∧ EqualSlots μ v c ∧
    ∃ R : (I × Fin (N^2)) → (I × Fin (N^2)) → Prop, (∀ i j, ReflTransGen R i j) ∧
      ∀ i j, R i j → Motion μ A c (swap i j)

variable [IsFiniteMeasure μ]

theorem Refinements.approximate (ha : Refinements μ A v a) (hv : 0 < v)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hB : Stochastic B) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, MeasurePreserving f μ μ ∧ ∀ i j,
      |μ.real (transition a (a ∘ f) i j) - v * B i j| < ε := by
  obtain ⟨N,hN,h⟩ := refine_grid hB (div_pos (half_pos he) hv)
  obtain ⟨c,rfl,hs,R,hr,hm'⟩ := ha N hN
  obtain ⟨P,hp,hp'⟩ := h R hr
  obtain ⟨f,hf,hf',hf''⟩ := (hp.motion hi hm hm').transitions hs (half_pos he)
  refine ⟨f,hf,hf',fun i j => ?_⟩
  apply (abs_sub_le _ _ _).trans_lt
  rw [← add_halves ε]
  apply add_lt_add (hf'' i j)
  rw [← mul_sub,abs_mul,abs_of_pos hv,mul_comm]
  exact (lt_div_iff₀ hv).mp (hp' i j)

end SingleControl.Grid
