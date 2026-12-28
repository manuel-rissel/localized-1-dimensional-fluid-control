module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.InteractionRule
public import ScalarForcing.LoopLinear

/-! # Solving through an intermediate value in the linearized Euler equation -/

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

theorem scalar_linear (hw : Linearized Y s S W) (a : ℝ) :
    Linearized Y s S (fun t => a • W t) := by
  refine ⟨fun t ht => solenoidalFields.smul_mem _ (hw.sol t ht),?_⟩
  intro n t ht
  change HasDerivAt _ (-mixed n (Y t) (a • W t)) t
  simp only [map_smul,mixed_scale,← smul_neg]
  exact (hw.deriv n t ht).const_smul a

theorem subinterval (hw : Linearized Y s S W) (ha : s ≤ a) (hb : b ≤ S) : Linearized Y a b W :=
  ⟨fun t ht => hw.sol t (Icc_subset_Icc ha hb ht),fun n t ht =>
    hw.deriv n t (Icc_subset_Icc ha hb ht)⟩

theorem backward_linear (hw : Linearized (fun t => -Y (s-t)) 0 s W) :
    Linearized Y 0 s (fun t => W (s-t)) := by
  have hr {t : ℝ} (ht : t ∈ Icc 0 s) : s-t ∈ Icc (0:ℝ) s :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨fun t ht => hw.sol _ (hr ht),?_⟩
  intro n t ht
  have hd := (hw.deriv n _ (hr ht)).scomp t ((hasDerivAt_id' t).const_sub s)
  have hm := AdjointEvolution.mixed_smul n (Y t) (W (s-t)) (-1)
  rw [show (-1 : ℝ) • Y t = -Y t from neg_one_smul ℝ (Y t),neg_one_smul] at hm
  rw [sub_sub_cancel,hm,neg_neg,neg_one_smul] at hd
  exact hd

theorem linear_unique (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hw : Linearized Y s S W) (hu : Linearized Y s S U) (he : W s = U s) : W S = U S := by
  obtain ⟨C,_,h⟩ := order_one_bound hy hs
  have hd := h W U hw hu
  rw [he,dist_self,mul_zero] at hd
  exact realize_injective 1 (dist_le_zero.mp hd)

/-- Solve through any smooth value, including at an endpoint. Reversing
the background changes its sign and keeps its constant source. -/
theorem through (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hv : v ∈ solenoidalFields) : ∃ W, Linearized Y 0 S W ∧ W s = v := by
  obtain ⟨U,hu,hi⟩ := smooth_between (hy.initial hs.2).reverse (left_mem_Icc.mpr hs.1) hv
  obtain ⟨W,hw,he⟩ := smooth_between hy (left_mem_Icc.mpr (hs.1.trans hs.2))
    (hu.sol _ (right_mem_Icc.mpr hs.1))
  refine ⟨W,hw,?_⟩
  have h := linear_unique (hy.initial hs.2) (left_mem_Icc.mpr hs.1) (subinterval hw le_rfl hs.2)
    (backward_linear hu) (by simpa using he)
  simpa only [sub_self,hi] using h

open DerivativeEnergyNorm HigherEnergyEvolution

/-- A common order-one bound, independent of the insertion time. -/
theorem uniform_bound (hy : Driven F S Y) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) S, ∀ U V, Linearized Y s S U → Linearized Y s S V →
      dist (realize 1 (U S)) (realize 1 (V S)) ≤
        C * dist (realize 1 (U s)) (realize 1 (V s)) := by
  obtain ⟨M,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.background.cont (1+3))
  have hM := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hS))
  let E := Real.exp (2 * backgroundCoefficient 1 M * S)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨Real.sqrt E * comparisonConstant 1,
    mul_nonneg (Real.sqrt_nonneg _) (comparisonConstant_nonneg _),?_⟩
  intro s hs U V hu hv
  have sub := Icc_subset_Icc_left (b := S) hs.1
  have h := linear_bound 1 (hu.sub hv) hs.2 (fun t ht => hy.sol t (sub ht))
    hM fun t ht => hb _ (sub ht)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energyNorm_le 1 _) (Real.sqrt_nonneg E))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
  rw [mul_pow,Real.sq_sqrt hE]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_self S hs.1)
      (mul_nonneg zero_le_two (backgroundCoefficient_nonneg _ hM)))) (sq_nonneg _))

end Planar.TorusCriterion
