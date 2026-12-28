module
public import SingleControl.HigherTorusMixed

/-! The scalar mild equation carried by the true velocity propagator. -/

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
local notation "I" => Time S

open ForcedEvolution (phase phase_complete)
open UniformPeriodic (X state view)

open ControlFoundations.Registry
open Planar.Linearised.Periodic
open Planar.Linearised.Periodic.Return
open PhysicalObservations (representativeField lift_representativeField)
open AutonomousVorticityEvolution (constantField)
open AutonomousVorticityInvariants (constantField_divergence)
open GlobalVectorCalculus (planarCurl)
open LinearizedVorticityOperator (mixed realize_mixed)
open RealSmoothSobolev (ofSmooth)
variable (A : Operators S (background Y))
open SingleControl.HigherEuler
open Planar.TorusCriterion (subinterval)

def rotation (W : ℝ → SmoothField) (r : I) := curlMap (realize 1 (W r))

theorem continuous_rotation (hw : Linearized Y 0 S W) :
    Continuous (rotation (S := S) W) := by
  have hc : ContinuousOn (fun r => realize 1 (W r)) (Icc 0 S) :=
    fun t ht => (hw.deriv 1 t ht).continuousAt.continuousWithinAt
  exact curlMap.continuous.comp hc.domRestrict

theorem mean_equal (hy : Driven F S Y) (hw : Linearized Y 0 S W) (t s : I) :
    physicalMean (W t) = physicalMean (W s) :=
  (mean_transport (hy.initial t.property.2) (left_mem_Icc.mpr t.property.1)
    (subinterval hw le_rfl t.property.2)).trans
      (mean_transport (hy.initial s.property.2) (left_mem_Icc.mpr s.property.1)
        (subinterval hw le_rfl s.property.2)).symm

def load (c : Plane) (r : ℝ) := drift A c (A.flow.transport.clip r)

theorem continuous_load (c : Plane) : Continuous (load A c) :=
  (drift A c).continuous.comp A.flow.transport.clip_continuous

theorem transported_derivative (hy : Driven F S Y) (hw : Linearized Y 0 S W)
    (b t s : I) :
    HasDerivWithinAt (frame A.flow.transport b (rotation W))
      (source A.flow.transport
        (net A.flow.transport (perturbation A.path) (load A (physicalMean (W s))) (rotation W))
        b t) (Icc 0 S) t := by
  have hd := hw.deriv 1 t t.property
  rw [← realize_mixed] at hd
  have he := curlMap.hasFDerivAt.comp_hasDerivAt (t:ℝ) hd
  rw [map_neg] at he
  have hp := A.transport_product b t (fun r => curlMap (realize 1 (W r))) _ he
    (RealCurl.field (W t)) (curlMap_scalar _)
  have e (a b c : Scalar) : -(a+b-c)+a = c-b := by abel
  rw [mixed_curl A t (hy.sol t t.property) _ (hw.sol t t.property),mean_equal hy hw t s,e] at hp
  simp only [source,net,load,Kernel.clip_eq]
  refine hp.congr ?_ ?_
  · intro r hr
    unfold frame rotation
    rw [show (A.flow.transport.clip r : ℝ) = r from
      congrArg Subtype.val (projIcc_of_mem A.flow.transport.time hr)]
  · simp only [frame,rotation,Kernel.clip_eq]

theorem orbit_mild (hy : Driven F S Y) (hw : Linearized Y 0 S W) (s : I) :
    Mild A.flow.transport (perturbation A.path) (rotation W s)
      (load A (physicalMean (W s))) s (rotation W) := by
  let g := load A (physicalMean (W s))
  have hc := continuous_load A (physicalMean (W s))
  have hz := continuous_rotation hw
  apply (mild_iff hc.integrableOn_Icc hz).mpr
  intro t
  let N := perturbation A.path
  let U := A.flow.transport
  have hi := between_int (source_int U (net_int U N hc.integrableOn_Icc hz) t) s t
  have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (frame_cont U t hz).continuousOn (f' := source U (net U N g (rotation W)) t) (by
      intro r hr
      have h : r ∈ Ioo 0 S := Ioo_subset_Ioo (le_min s.property.1 t.property.1)
        (max_le s.property.2 t.property.2) hr
      let a : I := ⟨r,Ioo_subset_Icc_self h⟩
      exact ((transported_derivative A hy hw t a s).hasDerivAt
        (Icc_mem_nhds h.1 h.2)).hasDerivWithinAt) hi
  simp only [frame,Kernel.clip_eq,show U.op t t (rotation W t) = rotation W t
    from A.flow.laws.diag _ _] at hh
  exact (sub_eq_iff_eq_add'.mp hh.symm)

end SingleControl.HigherTorus
