module
public import SingleControl.EnergyTorusGraph
public import SingleControl.OrbitDifferenceTorusReturn

/-! # Solving through a periodic intermediate value along a variably forced trajectory -/

@[expose] public noncomputable section
namespace SingleControl.Phases.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_scale)
open ControlFoundations.AdjointMean (average)
open Planar.TorusCriterion (subinterval backward_linear slope_zero B_deriv tangent)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {F : Family}
  {Y Z W U D : ℝ → SmoothField} {v : SmoothField} {s S t a b : ℝ}
  {k : Energy.Forcing}

theorem linear_unique (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hw : Linearized Y s S W) (hu : Linearized Y s S U) (he : W s = U s) : W S = U S := by
  obtain ⟨C,_,h⟩ := estimate 1 hy hs
  have hd := h W U hw hu
  rw [he,dist_self,mul_zero] at hd
  exact realize_injective 1 (dist_le_zero.mp hd)

theorem between (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hv : v ∈ solenoidalFields) : ∃ W, Linearized Y s S W ∧ W s = v := by
  rcases hs.2.eq_or_lt with rfl|hlt
  · exact Planar.TorusCriterion.smooth_at_end Y _ hv
  exact smooth_evolution hy ⟨hs.1,hlt⟩ hv

theorem through (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hv : v ∈ solenoidalFields) : ∃ W, Linearized Y 0 S W ∧ W s = v := by
  obtain ⟨U,hu,hi⟩ := between (hy.initial hs.2).reverse (left_mem_Icc.mpr hs.1) hv
  obtain ⟨W,hw,he⟩ := between hy (left_mem_Icc.mpr (hs.1.trans hs.2))
    (hu.sol _ (right_mem_Icc.mpr hs.1))
  refine ⟨W,hw,?_⟩
  have h := linear_unique (hy.initial hs.2) (left_mem_Icc.mpr hs.1) (subinterval hw le_rfl hs.2)
    (backward_linear hu) (by simpa using he)
  simpa only [sub_self,hi] using h

open DerivativeEnergyNorm HigherEnergyEvolution

open Planar.TorusCriterion (linear_bound)

theorem uniform_bound (m : ℕ) (hy : Driven F S Y) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) S, ∀ U V, Linearized Y s S U → Linearized Y s S V →
      dist (realize m (U S)) (realize m (V S)) ≤
        C * dist (realize m (U s)) (realize m (V s)) := by
  obtain ⟨M,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.background.cont (m+3))
  have hM := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hS))
  let E := Real.exp (2 * backgroundCoefficient m M * S)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨Real.sqrt E * comparisonConstant m,
    mul_nonneg (Real.sqrt_nonneg _) (comparisonConstant_nonneg _),?_⟩
  intro s hs U V hu hv
  have sub := Icc_subset_Icc_left (b := S) hs.1
  have h := linear_bound m (hu.sub hv) hs.2 (fun t ht => hy.sol t (sub ht))
    hM fun t ht => hb _ (sub ht)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energyNorm_le m _) (Real.sqrt_nonneg E))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
  rw [mul_pow,Real.sq_sqrt hE]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_self S hs.1)
      (mul_nonneg zero_le_two (backgroundCoefficient_nonneg _ hM)))) (sq_nonneg _))


end SingleControl.Phases.Periodic
