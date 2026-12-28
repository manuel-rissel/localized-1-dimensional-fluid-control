module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Energy

/-! # Smooth evolution and continuous dependence for linearized Euler -/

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

open CoreTransportSobolev (projectedMixed)
open ScalarForcing.Coast

variable {F : SmoothField} {Y W V : ℝ → SmoothField} {s S ν : ℝ}

/-- The viscosity correction cancels when taking differences. -/
theorem homogeneous_of_affine (hw : Affine ν S Y W) (hv : Affine ν S Y V) :
    Homogeneous S Y (fun t => W t - V t) := by
  refine ⟨fun t ht => solenoidalFields.sub_mem (hw.sol t ht) (hv.sol t ht),?_⟩
  intro m t ht
  have he : projectedMixed m (Y t) (W t - V t : SmoothField) (smooth _) (smooth _)
      (periodic _) (periodic _) =
      projectedMixed m (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _) -
      projectedMixed m (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) :=
    HydrodynamicError.projectedMixed_sub_right m _ _ _ (smooth _) (smooth _) (smooth _)
      (periodic _) (periodic _) (periodic _)
  simp only [map_sub,he]
  convert (hw.deriv m t ht).fun_sub (hv.deriv m t ht) using 1
  abel

theorem smooth_homogeneous (hS : 0 < S) (hy : Driven F S Y)
    {v : SmoothField} (hv : v ∈ solenoidalFields) :
    ∃ W : ℝ → SmoothField, Homogeneous S Y W ∧ W 0 = v := by
  have h := affine (ConstructedSmoothEvolution.smoothForce 1 zero_lt_one) zero_le_one hS hy
  obtain ⟨U,hu,hi⟩ := h _ hv
  obtain ⟨V,hv,hi'⟩ := h _ solenoidalFields.zero_mem
  exact ⟨_, homogeneous_of_affine hu hv,by simp [hi,hi']⟩

theorem restrict_linear (hw : Linearized Y s S W) :
    Homogeneous (S-s) (fun t => Y (s+t)) (fun t => W (s+t)) := by
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) (S-s)) : s+t ∈ Icc s S :=
    ⟨le_add_of_nonneg_right ht.1,by linarith [ht.2]⟩
  refine ⟨fun t ht => hw.sol _ (hs t ht),?_⟩
  intro n t ht
  have hd := (hw.deriv n _ (hs t ht)).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at hd
  exact hd

theorem linear_of_restrict (hw : Homogeneous (S-s) (fun t => Y (s+t)) W) :
    Linearized Y s S (fun t => W (t-s)) := by
  have hs (t : ℝ) (ht : t ∈ Icc s S) : t-s ∈ Icc (0:ℝ) (S-s) :=
    ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 s⟩
  refine ⟨fun t ht => hw.sol _ (hs t ht),?_⟩
  intro n t ht
  have hd := (hw.deriv n _ (hs t ht)).scomp t ((hasDerivAt_id' t).sub_const s)
  rw [one_smul,add_sub_cancel] at hd
  exact hd

theorem smooth_evolution (hy : Driven F S Y) (hs : s ∈ Ico (0:ℝ) S)
    {v : SmoothField} (hv : v ∈ solenoidalFields) :
    ∃ W, Linearized Y s S W ∧ W s = v := by
  obtain ⟨W,hW,h0⟩ := smooth_homogeneous (sub_pos.mpr hs.2) (hy.tail hs.1) hv
  exact ⟨_,linear_of_restrict hW,by simpa using h0⟩

theorem mean_transport (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) (hw : Linearized Y s S W) :
    physicalMean (W S) = physicalMean (W s) := by
  have hh := ScalarForcing.homogeneous_mean (sub_nonneg.mpr hs.2) (hy.tail hs.1).sol
    (restrict_linear hw)
  simpa only [add_sub_cancel,add_zero] using hh

open DerivativeEnergyNorm

/-- A common continuity estimate for every pair of solutions. -/
theorem order_one_bound (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V, Linearized Y s S U → Linearized Y s S V →
      dist (realize 1 (U S)) (realize 1 (V S)) ≤
        C * dist (realize 1 (U s)) (realize 1 (V s)) := by
  have sub := Icc_subset_Icc_left (b := S) hs.1
  obtain ⟨M,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.background.cont (1+3))
  have hM := (norm_nonneg _).trans (hb s hs)
  let E := Real.exp (2 * HigherEnergyEvolution.backgroundCoefficient 1 M * (S-s))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨Real.sqrt E * comparisonConstant 1,
    mul_nonneg (Real.sqrt_nonneg _) (comparisonConstant_nonneg _),?_⟩
  intro U V hu hv
  have h := linear_bound 1 (hu.sub hv) hs.2 (fun t ht => hy.sol t (sub ht))
    hM fun t ht => hb _ (sub ht)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energyNorm_le 1 _) (Real.sqrt_nonneg E))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
  rw [mul_pow,Real.sq_sqrt hE]
  exact h

end Planar.TorusCriterion
