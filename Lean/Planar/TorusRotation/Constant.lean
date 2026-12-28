module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Transport

/-! # The constant-force return for arbitrary smooth backgrounds -/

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

theorem corrected_bound (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hp : PreservesFrom A Y S) (hd : physicalMean D = 0) (hD : realize 1 D ∈ A)
    {K W : ℝ → ℝ → SmoothField}
    (hk : ∀ t ∈ Icc s S, Linearized Y 0 S (K t) ∧ K t t = D)
    (hw : ∀ t ∈ Icc s S, Linearized Y 0 S (W t) ∧ W t t = Z t)
    (φ : H1 →L[ℝ] ℝ) (hφ : ∀ y ∈ A, φ y = 0) :
    ∃ C : ℝ, ∀ t ∈ Icc s S, ∀ x ∈ Icc s S,
      dist (φ (realize 1 (W x S))) (φ (realize 1 (W t S))) ≤
        C * ‖realize 1 (Z x) - (x-t) • realize 1 D - realize 1 (W t x)‖ := by
  obtain ⟨M,_,hM⟩ := uniform_bound hy (hs.1.trans hs.2)
  refine ⟨‖φ‖*M,?_⟩
  intro t ht x hx
  have hx' : x ∈ Icc (0:ℝ) S := ⟨hs.1.trans hx.1,hx.2⟩
  obtain ⟨hK,hK'⟩ := hk x hx
  obtain ⟨hW,hW'⟩ := hw x hx
  have h₀ := hφ _ (hp x hx' _ (subinterval hK hx'.1 le_rfl) (by rwa [hK']) (by rwa [hK']))
  have h := hM x hx' _ _ (subinterval (hW.sub (scalar_linear hK (x-t))) hx'.1 le_rfl)
    (subinterval (hw t ht).1 hx'.1 le_rfl)
  simp only [dist_eq_norm,map_sub,map_smul,hK',hW'] at h
  rw [dist_eq_norm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg φ))
  refine le_trans ?_ (φ.le_opNorm _)
  rw [map_sub,map_sub,map_smul,h₀,smul_zero,sub_zero]

/-- The flow of the linearized equation with constant forcing in `A`
takes initial data in `A` back to `A`. To differentiate a terminal
observable at `t`, subtract the solution through the force at `x`
times `x-t`. Its terminal value is annihilated, and the remaining
order-one error has derivative zero. -/
theorem constant_return (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hc : IsClosed (A : Set H1)) (hp : PreservesFrom A Y S)
    (hsol : D ∈ solenoidalFields) (hd : physicalMean D = 0) (hD : realize 1 D ∈ A)
    (hz : Inhomogeneous Y D s S Z) (hz₀ : physicalMean (Z s) = 0) (he : realize 1 (Z s) ∈ A) :
    realize 1 (Z S) ∈ A := by
  rcases hs.2.eq_or_lt with heq|hlt
  · rwa [← heq]
  obtain ⟨K,hk⟩ := family_through (Z := fun _ => D) hy hs (fun _ _ => hsol)
  obtain ⟨W,hw⟩ := family_through hy hs hz.sol
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish A hc _).mpr
  intro φ hφ
  obtain ⟨C,h⟩ := corrected_bound hy hs hp hd hD hk hw φ hφ
  let f := fun t => φ (realize 1 (W t S))
  have hder (t : ℝ) (ht : t ∈ Icc s S) : HasDerivWithinAt f 0 (Icc s S) t := by
    obtain ⟨hW,hW'⟩ := hw t ht
    apply slope_zero (C := C) (hz.first_order ht (subinterval hW hs.1 le_rfl) hW')
    intro x hx
    rw [hW',sub_self,zero_smul,sub_zero,sub_self,dist_zero_right]
    exact h t ht x hx
  have hh := constant_of_derivWithin_zero (fun t ht => (hder t ht).differentiableWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc hlt _ (Ico_subset_Icc_self ht))) S (right_mem_Icc.mpr hs.2)
  obtain ⟨hws,hws'⟩ := hw s (left_mem_Icc.mpr hs.2)
  have h₀ := hφ _ (hp s hs _ (subinterval hws hs.1 le_rfl) (by rwa [hws']) (by rwa [hws']))
  unfold f at hh
  rwa [(hw S (right_mem_Icc.mpr hs.2)).2,h₀] at hh

end Planar.TorusCriterion
