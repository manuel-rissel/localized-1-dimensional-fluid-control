module
public import SingleControl.FreeEvolutionLoad
import Boundary.ModeConstruction
import Mathlib.Tactic.Ring

/-! # Transforming the variational equation and its energy class -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open TorusEvolution (scaled_time)

theorem scaled_flux (k : VelocityInterpolation Ω K) (w : ℝ → X Ω) (v : X Ω) (t ν : ℝ)
    (F : ℝ → H Ω) :
    velocityRHS k ν (fun r => ν^2 • F (ν*r)) (fun r => ν • w (ν*r)) t v =
      ν^2 * velocityRHS k 1 F w (ν*t) v := by
  simp only [velocityRHS_apply,convectionForm,map_smul,k.row_smul_left,k.row_smul_right,
    real_inner_smul_right,← Finset.mul_sum]
  ring

theorem scaled_equation (hν : 0 < ν) (hR : ν*T ≤ R)
    (q : EnergyVelocity Ω 1 R y G) (hg : (fun r => ν^2 • G (ν*r)) =ᵐ[τ] F)
    (k : VelocityInterpolation Ω K) (t : ℝ) (ht : t ∈ Icc 0 T) (v : X Ω) :
    ⟪val Ω v,ν • q.U (ν*t)⟫_ℝ = ⟪val Ω v,ν • y⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS k ν F (fun z => ν • q.w (ν*z)) r v := by
  rw [real_inner_smul_right,real_inner_smul_right,q.equation k _ (scaled_time hν hR ht),
    mul_add]
  congr 1
  have h : (∫ r in (0:ℝ)..t, ν^2 * velocityRHS k 1 G q.w (ν*r) v) =
      ν * ∫ r in (0:ℝ)..ν*t, velocityRHS k 1 G q.w r v := by
    rw [intervalIntegral.integral_const_mul,sq,mul_assoc ν ν,
      intervalIntegral.mul_integral_comp_mul_left (f := fun r => velocityRHS k 1 G q.w r v) ν,mul_zero]
  rw [← h]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hg] with r hr
  rw [← scaled_flux k q.w v r ν G,velocityRHS_apply,velocityRHS_apply,hr]

theorem scaled_solution (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    (q : EnergyVelocity Ω 1 R y G) (hx : ν • y = x)
    (hg : (fun r => ν^2 • G (ν*r)) =ᵐ[τ] F) :
    ∃ a : EnergyVelocity Ω ν T x F,
      a.U = (fun t => ν • q.U (ν*t)) ∧ a.w = (fun t => ν • q.w (ν*t)) := by
  subst x
  have hm := scaled_time hν hR
  have hc : Measure.QuasiMeasurePreserving (fun r => ν*r) τ (volume.restrict (Icc 0 R)) :=
    (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict hm
  refine ⟨{
    U := fun t => ν • q.U (ν*t)
    w := fun t => ν • q.w (ν*t)
    continuous := (continuous_const (y := ν)).continuousOn.smul (q.continuous.comp
      (continuous_const.mul continuous_id).continuousOn hm)
    initial := by rw [mul_zero,q.initial]
    tangent := fun _ ht => (Solenoidal Ω).smul_mem ν (q.tangent _ (hm ht))
    energy := scaled_mem hν hT hR q.energy
    agrees := ?_
    equation := fun k => scaled_equation hν hR q hg k },rfl,rfl⟩
  filter_upwards [hc.ae q.agrees] with r hr
  rw [map_smul,hr]

end SingleControl.FreeEvolution
