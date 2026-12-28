module
public import SingleControl.WavePacketField
public import SingleControl.WavePacketReal
public import SingleControl.WavePacketSample
public import Mathlib.Analysis.Calculus.VectorField

/-! # Direct evaluation of the common terms in the vector-field Lie algebra -/

@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Set
open scoped ContDiff

variable {U : Set ℝ}

/-- Direct interpretation by real vector fields. The only primitives are
the two phases of each nonconstant harmonic mode with a frozen multiplier. -/
def Term.evalField : Term U → ℝ → ℝ → (ℝ × ℝ → ℝ × ℝ)
  | .zero, _, _ => 0
  | .leaf n _ sine a, z, t => (a t * z) •
      field (if sine then imPart (mode n) else rePart (mode n))
  | .add P Q, z, t => P.evalField z t + Q.evalField z t
  | .scale c P, z, t => c • P.evalField z t
  | .comm P Q, z, t => VectorField.lieBracket ℝ (P.evalField z t) (Q.evalField z t)

theorem Term.evalField_eq (P : Term U) (z t : ℝ) :
    P.evalField z t = field (P.eval z t) := by
  induction P with
  | zero => exact field_zero.symm
  | leaf n hn sine a =>
    cases sine
    · exact (field_scale (rePart (mode n)) (a t * z)).symm
    · exact (field_scale (imPart (mode n)) (a t * z)).symm
  | add P Q ih ik =>
    rw [Term.evalField, Term.eval, ih, ik, field_add (P.smooth z t) (Q.smooth z t)]
  | scale c P ih =>
    rw [Term.evalField, Term.eval, ih, field_scale]
  | comm P Q ih ik =>
    rw [Term.evalField, Term.eval, ih, ik]
    exact (field_bracket (P.smooth z t) (Q.smooth z t)).symm

theorem Term.evalField_smooth (P : Term U) (z t : ℝ) :
    ContDiff ℝ ∞ (P.evalField z t) := by
  rw [P.evalField_eq]
  exact (P.smooth z t).field_smooth

theorem Term.periodic (P : Term U) (z t : ℝ) :
    Function.Periodic (P.eval z t) (2 * Real.pi) := by
  induction P with
  | zero => exact fun _ => rfl
  | leaf n hn sine a =>
    intro x
    funext D
    simp only [Term.eval,mode,wave_periodic]
  | add P Q ih ik => exact ih.add ik
  | scale c P ih =>
    intro x
    funext D
    simp only [Term.eval,ih x]
  | comm P Q ih ik =>
    have h₁ := dx_periodic (P.smooth z t) ih
    have h₂ := dx_periodic (Q.smooth z t) ik
    have k₁ : Function.Periodic (dd (P.eval z t)) (2 * Real.pi) := row_periodic ih 1
    have k₂ : Function.Periodic (dd (Q.eval z t)) (2 * Real.pi) := row_periodic ik 1
    exact (h₁.mul k₂).sub (k₁.mul h₂)

theorem Term.evalField_periodic (P : Term U) (z t x D : ℝ) :
    P.evalField z t (x + 2 * Real.pi,D) = P.evalField z t (x,D) := by
  have hp := P.periodic z t
  have hd : Function.Periodic (dd (P.eval z t)) (2 * Real.pi) := row_periodic hp 1
  rw [P.evalField_eq, field, field, hd x, dx_periodic (P.smooth z t) hp x]

/-- One compact set suffices for every frozen weight, angle and depth. -/
theorem Term.support (P : Term U) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ U ∧ ∀ t ∉ K, ∀ z, P.eval z t = 0 := by
  induction P with
  | zero => exact ⟨∅,isCompact_empty,empty_subset _,fun _ _ _ => rfl⟩
  | leaf n hn sine a =>
    refine ⟨tsupport a,a.compact,a.inside,fun t ht z => ?_⟩
    funext x D
    simp [Term.eval,image_eq_zero_of_notMem_tsupport ht]
  | scale c P ih =>
    obtain ⟨K,hk,hu,he⟩ := ih
    refine ⟨K,hk,hu,fun t ht z => ?_⟩
    funext x D
    simp [Term.eval,he t ht z]
  | add P Q ih ik =>
    obtain ⟨K,hk,hu,he⟩ := ih
    obtain ⟨L,hl,hv,hf⟩ := ik
    refine ⟨K ∪ L,hk.union hl,union_subset hu hv,fun t ht z => ?_⟩
    rw [Term.eval,he t (fun h => ht (.inl h)) z,hf t (fun h => ht (.inr h)) z,add_zero]
  | comm P Q ih ik =>
    obtain ⟨K,hk,hu,he⟩ := ih
    obtain ⟨L,hl,hv,hf⟩ := ik
    refine ⟨K ∪ L,hk.union hl,union_subset hu hv,fun t ht z => ?_⟩
    rw [Term.eval,he t (fun h => ht (.inl h)) z,hf t (fun h => ht (.inr h)) z]
    funext x D
    simp [bracket,dd,dx]

theorem Term.evalField_support (P : Term U) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ U ∧ ∀ t ∉ K, ∀ z, P.evalField z t = 0 := by
  obtain ⟨K,hk,hu,he⟩ := P.support
  exact ⟨K,hk,hu,fun t ht z => by rw [P.evalField_eq, he t ht z, field_zero]⟩

end SingleControl.WavePacket
