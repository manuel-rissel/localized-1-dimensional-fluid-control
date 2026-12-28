module
public import SingleControl.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One rearrangement for an entire class of tests

The coupling can be specified by a pair of random variables with
prescribed marginal laws. The source coordinate is listed first.
-/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {a : X → Option I} {v : ℝ} {A : Set (X → X)} {r s : Y → X}

private theorem pull_mass (hr : MeasurePreserving r ν μ) {E : Set X} (hm : MeasurableSet E) :
    ν.real (r ⁻¹' E) = μ.real E :=
  congrArg ENNReal.toReal (hr.measure_preimage hm.nullMeasurableSet)

variable [Fintype I] [DecidableEq I] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Refinements.test (ha : Refinements μ A v a) (heq : EqualCells μ v a) (hv : 0 < v)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, MeasurePreserving f μ μ ∧
    ∀ {M δ : ℝ}, 0 ≤ M → 0 ≤ δ → ∀ {h g : X → ℝ} {u w : I → ℝ},
      Test a h u M δ → Test a g w M δ →
      |(∫ x, h x * g (f x) ∂μ) - ∫ y, h (r y) * g (s y) ∂ν| ≤
        4*μ.real univ*M*δ + (ε + 5*μ.real (hole a)) * M^2 := by
  obtain ⟨f,hf,hf',h⟩ :=
    ha.match_coupling hv hi hm (heq.comp hr) (heq.comp hs) he
  refine ⟨f,hf,hf',?_⟩
  intro M δ hM hd H G u w hh hg
  have h₁ := sample_error heq (heq.comp hf') hh (hg.comp hf'.measurable) hM hd
  have h₂ := sample_error (heq.comp hr) (heq.comp hs) (hh.comp hr.measurable)
    (hg.comp hs.measurable) hM hd
  have h₃ := (sample_bound hh.val hg.val hM).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have e₁ : μ.real (hole (a ∘ f)) = μ.real (hole a) := pull_mass hf' heq.hole_meas
  have e₂ : ν.real (hole (a ∘ r)) = μ.real (hole a) := pull_mass hr heq.hole_meas
  have e₃ : ν.real (hole (a ∘ s)) = μ.real (hole a) := pull_mass hs heq.hole_meas
  have e₄ : ν.real univ = μ.real univ := by
    simpa using pull_mass hr MeasurableSet.univ
  rw [e₁] at h₁
  rw [e₂,e₃,e₄] at h₂
  rw [e₃] at h₃
  simp only [Function.comp_apply] at h₁ h₂
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end SingleControl.Grid
