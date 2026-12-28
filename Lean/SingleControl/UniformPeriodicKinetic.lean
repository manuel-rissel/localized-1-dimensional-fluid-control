module
public import SingleControl.UniformPeriodicGaps

/-! # Kinetic comparison with arbitrary smooth solenoidal paths

The free parameter δ in Young's inequality can be set to the duration
of a whole rapid passage, independently of its subsequent subdivision.
-/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}

def embedding : ℝ := 4 * Real.pi * SobolevProduct.embeddingConstant

theorem embedding_nonneg : 0 ≤ embedding :=
  mul_nonneg (by positivity) SobolevProduct.embeddingConstant_nonneg

def rate (H δ : ℝ) : ℝ := 4 * (embedding * H) + 1 + δ⁻¹

theorem rate_nonneg (hH : 0 ≤ H) (hδ : 0 < δ) : 0 ≤ rate H δ := by
  have h := embedding_nonneg
  unfold rate
  positivity

structure Track (ν d H B : ℝ) (Y Z : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc 0 d, Y t ∈ solenoidalFields
  high : ∀ t ∈ Icc 0 d, ‖realize 3 (Y t)‖ ≤ H
  residual : ∀ t ∈ Icc 0 d, ∃ z : U0, HasDerivAt (fun r => realize 0 (Y r)) z t ∧
    ‖rhs 0 ν (Y t) (Z t) - z‖ ≤ B
  source : ContinuousOn (fun t => physical (Z t)) (Icc 0 d)

private theorem weighted_young (hδ : 0 < δ) {x y b c : ℝ} (hx : 0 ≤ x)
    (h : x ≤ b+c) : 2*x*y ≤ δ⁻¹*y^2 + 2*δ*(b^2+c^2) := by
  have h' : x^2 ≤ 2*(b^2+c^2) := by
    have hh := pow_le_pow_left₀ hx h 2
    linarith only [hh,sq_nonneg (b-c)]
  have he : 2*x*y ≤ δ⁻¹*y^2 + δ*x^2 := by
    rw [inv_mul_eq_div,← sub_le_iff_le_add,le_div_iff₀ hδ]
    linarith only [sq_nonneg (δ*x-y)]
  apply he.trans
  linarith only [mul_le_mul_of_nonneg_left h' hδ.le]

theorem change_source (ν : ℝ) (p q w : SmoothField) :
    ‖rhs 0 ν w p - rhs 0 ν w q‖ ≤ ‖physical p - physical q‖ / period := by
  rw [SmoothForcedStability.rhs_sub_same_state,EnergyApproximation.norm_physical,
    mul_div_cancel_left₀ _ period_pos.ne',zero_norm,TorusSobolev.projection_underlying,
    map_sub]
  exact TorusFourier.leray_norm_le _

theorem residual_sq (ν : ℝ) (p q w : SmoothField) {z : U0}
    (hz : ‖rhs 0 ν w q - z‖ ≤ B) (hδ : 0 < δ) (e : TorusFourier.TorusL2) :
    2 * (inner ℂ (rhs 0 ν w p - z).val e).re ≤ δ⁻¹ * ‖e‖^2 +
      2*δ*(B^2 + ‖physical p - physical q‖^2 / period^2) := by
  have he : ‖(rhs 0 ν w p - z).val‖ ≤ B + ‖physical p - physical q‖ / period := by
    rw [← zero_norm,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (change_source ν p q w) hz)
  have h := weighted_young hδ (norm_nonneg _) (y := ‖e‖) he
  rw [div_pow,mul_assoc] at h
  exact le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    zero_le_two) h

theorem kinetic (hν : 0 ≤ ν) (hδ : 0 < δ) (u v : SmoothField)
    (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (hH : ‖realize 3 v‖ ≤ H) (p q : SmoothField) {z : U0}
    (hz : ‖rhs 0 ν v q - z‖ ≤ B) :
    2 * (inner ℂ (rhs 0 ν u p - z).val (realize 0 (u-v)).val).re ≤
      rate H δ * ‖(realize 0 (u-v)).val‖^2 +
        2*δ*(B^2 + ‖physical p - physical q‖^2 / period^2) := by
  let e := (realize 0 (u-v)).val
  have h₁ := SmoothForcedStability.energy_derivative_bound hν u v p p hu hv
  have hz0 : (0 : U0).val = 0 := rfl
  simp only [sub_self,map_zero,hz0,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),
    add_zero] at h₁
  have hb : PhysicalEnergy.derivativeBound v ≤ embedding * H :=
    (derivativeBound_le_H3 v).trans (mul_le_mul_of_nonneg_left hH embedding_nonneg)
  have h₂ := residual_sq ν p q v hz hδ e
  have he : (rhs 0 ν u p - z).val =
      (rhs 0 ν u p - rhs 0 ν v p).val + (rhs 0 ν v p - z).val := by
    exact congrArg (fun v : U0 => v.val) (sub_add_sub_cancel _ _ _).symm
  rw [he,inner_add_left,Complex.add_re,rate]
  unfold e at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖(realize 0 (u-v)).val‖)]

end SingleControl.UniformPeriodic
