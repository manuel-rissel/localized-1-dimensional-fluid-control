module
public import SingleControl.HigherTorusGain
public import FlowAnalysis.PhysicalTrajectoryUniqueness

/-! Continuity of the sharp gradient norm from H³ continuity alone. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields smoothStates)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open CoreTransportSobolev (projectedMixed)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open Planar.Linearised
open scoped Topology ContDiff InnerProductSpace Interval
attribute [local irreducible] TorusSobolev.HasOrder
variable {F : Family} {Y Z W : ℝ → SmoothField} {v : SmoothField}
  {S a b t : ℝ} {M : ℝ → ℝ}

open PhysicalEnergy (unitCell)
open LocalizedBoundary.Spatial (Vec vectorEquiv)
open Energy (gradientOperator)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)

local instance : CompactSpace (↥unitCell) := isCompact_iff_compactSpace.mp isCompact_Icc

def jacobian (u : SmoothField) : C(↥unitCell,Vec →L[ℝ] Vec) :=
  ⟨fun x => gradientOperator u x,by
    have hh := ((smooth u).continuous_fderiv (by simp)).comp
      (continuous_subtype_val (p := fun x => x ∈ unitCell))
    unfold gradientOperator
    fun_prop⟩

theorem jacobian_sub (u v : SmoothField) : jacobian (u-v) = jacobian u - jacobian v := by
  apply ContinuousMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro z
  change gradientOperator (u.val-v.val) x z = gradientOperator u x z - gradientOperator v x z
  unfold gradientOperator
  rw [fderiv_sub ((smooth u).differentiable (by simp) _) ((smooth v).differentiable (by simp) _)]
  simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub]

def C₁ := ‖vectorEquiv.toContinuousLinearMap‖ *
  ((4 * Real.pi * SobolevProduct.embeddingConstant) * ‖vectorEquiv.symm.toContinuousLinearMap‖)

theorem bound_jacobian (v : SmoothField) : ‖jacobian v‖ ≤ C₁ * ‖realize 3 v‖ := by
  have hn := SobolevProduct.embeddingConstant_nonneg
  have hn₁ : 0 ≤ C₁ * ‖realize 3 v‖ := by unfold C₁; positivity
  apply ((jacobian v).norm_le hn₁).mpr
  intro x
  let L := vectorEquiv.toContinuousLinearMap
  let R := vectorEquiv.symm.toContinuousLinearMap
  let D := fderiv ℝ v.val x
  have hd : ‖D‖ ≤ (4 * Real.pi * SobolevProduct.embeddingConstant) * ‖realize 3 v‖ :=
    (PhysicalEnergy.norm_fderiv_le_derivativeBound v (smooth v) x.property).trans
      (derivativeBound_le_H3 v)
  refine (L.opNorm_comp_le (D.comp R)).trans ((mul_le_mul_of_nonneg_left
    ((D.opNorm_comp_le R).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg R)))
    (norm_nonneg L)).trans_eq ?_)
  unfold C₁ L R
  ring

theorem continuous_jacobian (hy : Driven F S Y) :
    ContinuousOn (fun t => ‖jacobian (Y t)‖) (Icc 0 S) := by
  intro t ht
  have h := (hy.background.cont 3 t ht).tendsto
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul C₁
  rw [mul_zero] at hl
  rw [ContinuousWithinAt]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hl
  intro r
  rw [Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le (jacobian (Y r)) (jacobian (Y t))).trans ?_
  simpa only [jacobian_sub,map_sub] using bound_jacobian (Y r - Y t)

theorem supremum (hy : Driven F S Y) (hS : 0 ≤ S) :
    ∃ M : ℝ → ℝ, Continuous M ∧ (∀ t, 0 ≤ M t) ∧ Majorant Y S M ∧
      ∀ t ∈ Icc 0 S, IsLeast {a : ℝ | 0 ≤ a ∧
        ∀ x ∈ unitCell, ‖gradientOperator (Y t) x‖ ≤ a} (M t) := by
  let K := projIcc (0:ℝ) S hS
  let M := fun t => ‖jacobian (Y (K t))‖
  have hk : Continuous K := continuous_projIcc
  have hc : Continuous M := (continuous_jacobian hy).domRestrict.comp hk
  have he (t) (ht : t ∈ Icc 0 S) : M t = ‖jacobian (Y t)‖ := by
    rw [show M t = ‖jacobian (Y (projIcc 0 S hS t))‖ from rfl,projIcc_of_mem hS ht]
  have hm : Majorant Y S M := by
    intro t ht x hx
    rw [he t ht]
    exact (jacobian (Y t)).norm_coe_le_norm ⟨x,hx⟩
  refine ⟨M,hc,fun t => norm_nonneg (jacobian (Y (K t))),hm,fun t ht => ⟨⟨norm_nonneg (jacobian (Y (K t))),hm t ht⟩,?_⟩⟩
  intro a ha
  rw [he t ht]
  exact ((jacobian (Y t)).norm_le ha.1).mpr (fun x => ha.2 _ x.property)

end SingleControl.HigherTorus
