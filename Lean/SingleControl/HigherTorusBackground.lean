module
public import SingleControl.HigherTorusGraph

/-! An arbitrary smooth divergence-free periodic path is driven by the
canonical smooth force ∂ₜY + P((Y·∇)Y). No force restriction is required. -/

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

open ForcedEvolution (phase phase_complete)
open UniformPeriodic (X state view)

open PhysicalForcedReference (field field_contDiff projectedField_divergence)
open CanonicalLinearizedProjection (stateFamily)
open LinearizedProjectionEvolution (realization derivativeRealization realization_hasDerivAt
    state_realization)
open CoreTransportSobolev (transport_periodic)
open PhysicalStress (transport)
open GlobalBackgroundEvolution (timeDerivative timeDerivative_periodic)
open PhysicalQuadratic (selfConvection)
open TorusSobolev (projection)
variable (B : Family)

def derivativeFamily : Family where
  value := timeDerivative B.value
  smooth := SmoothSobolevFamily.timeDerivative_joint_contDiff _ B.smooth
  periodic := timeDerivative_periodic _ B.smooth B.periodic

theorem convective_smooth : ContDiff ℝ ∞
    (Function.uncurry (fun t => transport (B.value t) (B.value t))) := by
  let V := Function.uncurry B.value
  have hV : ContDiff ℝ ∞ V := B.smooth
  have he : Function.uncurry (fun t => transport (B.value t) (B.value t)) =
      (fun p => fderiv ℝ V p (0,V p)) := by
    funext p
    exact PlanarSpacetimeCommutator.fderiv_slice_apply V
      (t := p.1) (x := p.2) (hV.differentiable (by simp) _) _
  rw [he]
  exact (hV.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hV)

def convection : Family where
  value t := transport (B.value t) (B.value t)
  smooth := convective_smooth B
  periodic t := transport_periodic (B.periodic t) (B.periodic t)

def drive : Family where
  value t := (derivativeFamily B).value t + (stateFamily (convection B)).value t
  smooth := (derivativeFamily B).smooth.add (stateFamily (convection B)).smooth
  periodic t x n := congrArg₂ (· + ·) ((derivativeFamily B).periodic t x n)
    ((stateFamily (convection B)).periodic t x n)

theorem projected_derivative (hS : 0 < S)
    (h : ∀ t ∈ Icc 0 S, field B t ∈ solenoidalFields) (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    projection (m : ℝ) (derivativeRealization B m t) = derivativeRealization B m t := by
  have hp := ((projection (m:ℝ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (realization_hasDerivAt B m t)
  have hd : HasDerivWithinAt (realization B m) (projection (m:ℝ)
      (derivativeRealization B m t)) (Icc 0 S) t :=
    hp.hasDerivWithinAt.congr_of_mem
      (fun r hr => (PhysicalPhaseSpace.projection_realize m _ (h r hr)).symm) ht
  have hu := uniqueDiffOn_Icc hS t ht
  exact (hd.derivWithin hu).symm.trans
    ((realization_hasDerivAt B m t).hasDerivWithinAt.derivWithin hu)

theorem driven_background (hS : 0 < S)
    (h : ∀ t ∈ Icc 0 S, field B t ∈ solenoidalFields) : Driven (drive B) S (field B) := by
  have he (t) : field (drive B) t =
      field (derivativeFamily B) t + field (stateFamily (convection B)) t := rfl
  refine ⟨?_,fun n => (field_contDiff (drive B) n).continuous.continuousOn,h,?_⟩
  · intro t ht
    rw [he]
    exact solenoidalFields.add_mem
      (PhysicalPhaseSpace.divergence_zero_of_projection_realize 0 (field (derivativeFamily B) t)
        (projected_derivative B hS h 0 t ht)) (projectedField_divergence (convection B) t)
  intro n t ht
  have he' : realize n (field (stateFamily (convection B)) t) =
      selfConvection n (field B t) (smooth _) (periodic _) := state_realization (convection B) n t
  rw [he,map_add,he',add_sub_cancel_right]
  exact realization_hasDerivAt B n t

end SingleControl.HigherTorus
