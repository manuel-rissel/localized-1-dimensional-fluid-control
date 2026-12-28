module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Through

/-! # First-order cancellation for a constant source -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open RealSmoothSobolev (realize_injective)
open CoreTransportSobolev (projectedMixed)
open ControlFoundations.RotationEquations (mixed)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale mixed_limit)
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection)
open LinearizedVorticityOperator (realize_mixed)
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

/-- Estimate slopes of an observable using the first-order error in an
inserted smooth state. -/
theorem slope_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {I : Set ℝ} {C : ℝ} (hg : HasDerivAt g 0 t)
    (h : ∀ x ∈ I, dist (f x) (f t) ≤ C * dist (g x) (g t)) :
    HasDerivWithinAt f 0 I t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h₀ := tendsto_zero_iff_norm_tendsto_zero.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt (s := I)))
  have h₁ := h₀.const_mul C
  rw [mul_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x hx.1) (norm_nonneg _)

/-- Smooth forced linearized equation. Its source is independent of time. -/
structure Inhomogeneous (Y : ℝ → SmoothField) (D : SmoothField)
    (s S : ℝ) (Z : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc s S, Z t ∈ solenoidalFields
  deriv : ∀ t ∈ Icc s S, HasDerivAt (fun x => realize 1 (Z x))
    (realize 1 D - mixed 1 (Y t) (Z t)) t

theorem Inhomogeneous.first_order (hz : Inhomogeneous Y D s S Z)
    (ht : t ∈ Icc s S) (hw : Linearized Y s S W) (he : W t = Z t) :
    HasDerivAt (fun x => realize 1 (Z x) - (x-t) • realize 1 D - realize 1 (W x)) 0 t := by
  have h := ((hz.deriv t ht).sub (((hasDerivAt_id' t).sub_const t).smul_const
    (realize 1 D))).sub (hw.deriv 1 t ht)
  rw [he,one_smul,sub_right_comm (realize 1 D),sub_self,zero_sub] at h
  change HasDerivAt _ (-mixed 1 (Y t) (Z t) - -mixed 1 (Y t) (Z t)) _ at h
  rwa [sub_self] at h

def PreservesFrom (A : Submodule ℝ H1) (Y : ℝ → SmoothField) (S : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) S, ∀ W : ℝ → SmoothField, Linearized Y t S W →
    physicalMean (W t) = 0 → realize 1 (W t) ∈ A → realize 1 (W S) ∈ A

theorem linear_preserves (hy : Driven F S Y) (hr : Returns A) (hS : 0 < S)
    (hf : physicalMean F = 0) (hY : ∀ t ∈ Icc (0:ℝ) S, physicalMean (Y t) = 0)
    (h₀ : realize 1 (Y 0) ∈ A) (he : realize 1 (Y S) ∈ A) (hF : realize 1 F ∈ A) :
    PreservesFrom A Y S := by
  have hm : Motion 0 S Y (fun _ => F) := by
    refine ⟨hy.sol,?_⟩
    intro n t ht
    rw [rhs,PhysicalPhaseSpace.projection_realize _ _ hy.force,zero_smul,sub_zero]
    exact hy.deriv n t ht
  intro t ht W hw hw₀ h
  exact hr S hS F Y hy.force hf hm hY h₀ he hF t ht _ _
    (subset_closure ⟨W,hw,hw₀,(mean_transport hy ht hw).trans hw₀,rfl⟩) h

theorem family_through (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (h : ∀ t ∈ Icc s S, Z t ∈ solenoidalFields) :
    ∃ W : ℝ → ℝ → SmoothField, ∀ t ∈ Icc s S, Linearized Y 0 S (W t) ∧ W t t = Z t := by
  have hh (t : ℝ) : ∃ W, t ∈ Icc s S → Linearized Y 0 S W ∧ W t = Z t := by
    by_cases ht : t ∈ Icc s S
    · obtain ⟨W,hw⟩ := through hy ⟨hs.1.trans ht.1,ht.2⟩ (h t ht)
      exact ⟨W,fun _ => hw⟩
    · exact ⟨0,fun hy => (ht hy).elim⟩
  choose W hw using hh
  exact ⟨W,hw⟩

end Planar.TorusCriterion
