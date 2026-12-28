module
public import SingleControl.HigherTorusVelocity
public import SingleControl.HigherTorusNorm

/-! Mean conservation and identification with the return-rule graph. -/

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
local notation "H₀" => Sobolev ((0 : ℕ) : ℝ)

open ForcedEvolution (phase phase_complete)
open UniformPeriodic (X state view)

open PhysicalMeanZeroDensity (meanPlane meanPlane_realize meanPlane_continuous)
open Planar.TorusCriterion (subinterval)
open PhysicalObservations (strong)
variable {U : Kernel S X}

theorem conserved (hy : Driven F S Y) (he : Agrees Y U) (t s : I) (x : X) :
    meanPlane 0 (U.op t s x).val = meanPlane 0 x.val := by
  have hc : Continuous (fun v : X => meanPlane 0 v.val) :=
    (meanPlane_continuous 0).comp continuous_subtype_val
  refine congrFun ((read_dense hy s).equalizer (hc.comp (U.op t s).continuous) hc ?_) x
  funext W
  change meanPlane 0 (U.op t s (read Y s W)).val = meanPlane 0 (read Y s W).val
  have hw : Linearized Y 0 S W.val := W.property
  have h : U.op t s (read Y s W) = read Y t W := he W.val hw t s
  rw [h]
  change meanPlane 0 (realize 0 (W.val t)) = meanPlane 0 (realize 0 (W.val s))
  rw [meanPlane_realize,meanPlane_realize]
  exact (mean_transport (hy.initial t.property.2) (left_mem_Icc.mpr t.property.1)
    (subinterval hw le_rfl t.property.2)).trans
      (mean_transport (hy.initial s.property.2) (left_mem_Icc.mpr s.property.1)
        (subinterval hw le_rfl s.property.2)).symm

theorem smooth_agreement (hy : Driven F S Y) (he : Agrees Y U) (s t : I)
    (hs : s ≤ t) (hw : Linearized Y s t W) :
    U.op t s (state (W s) (hw.sol s (left_mem_Icc.mpr hs))) =
      state (W t) (hw.sol t (right_mem_Icc.mpr hs)) := by
  obtain ⟨Z,hz,hi⟩ := Phases.Periodic.through hy s.property (hw.sol s (left_mem_Icc.mpr hs))
  have hf := Phases.Periodic.linear_unique (hy.initial t.property.2) ⟨s.property.1,hs⟩
    (subinterval hz s.property.1 t.property.2) hw hi
  have hi' : state (W s) (hw.sol s (left_mem_Icc.mpr hs)) = state (Z s) (hz.sol s s.property) :=
    Subtype.ext (congrArg (realize 0) hi.symm)
  rw [hi',he Z hz]
  exact Subtype.ext (congrArg (realize 0) hf)

private theorem closed_graph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) (hc : IsClosed (P : Set E)) (L : P →L[ℝ] P) :
    IsClosed {p : E × E | ∃ x : P, x.val = p.1 ∧ (L x).val = p.2} := by
  let f : P × E → E × E := fun p => (p.1.val,p.2)
  have hf : IsClosedMap f := (hc.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id).isClosedMap
  have he : {p : E × E | ∃ x : P, x.val = p.1 ∧ (L x).val = p.2} =
      f '' {p : P × E | (L p.1).val = p.2} := by
    ext p
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(x,p.2),h,Prod.ext hx rfl⟩
    rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨x,rfl,h⟩
  rw [he]
  exact hf _ (isClosed_eq (continuous_subtype_val.comp (L.continuous.comp continuous_fst))
    continuous_snd)

theorem graph_agreement (hy : Driven F S Y) (he : Agrees Y U) (s t : I)
    (hs : s ≤ t) {x y : H₀} (h : (x,y) ∈ Graph 0 Y s t) :
    ∃ v : X, v.val = x ∧ (U.op t s v).val = y := by
  refine closure_minimal ?_ (closed_graph (phase 0) (smoothStates 0).isClosed_topologicalClosure
    (U.op t s)) h
  rintro _ ⟨W,hw,_,_,rfl⟩
  exact ⟨_,rfl,congrArg Subtype.val (smooth_agreement hy he s t hs hw)⟩

theorem graph_iff (hy : Driven F S Y) (he : Agrees Y U) (s t : I)
    (hs : s ≤ t) (x : X) (hx : x.val ∈ (strong 0).topologicalClosure) (y : H₀) :
    (x.val,y) ∈ Graph 0 Y s t ↔ y = (U.op t s x).val := by
  have hu (z : H₀) (h : (x.val,z) ∈ Graph 0 Y s t) : z = (U.op t s x).val := by
    obtain ⟨v,hv,he'⟩ := graph_agreement hy he s t hs h
    rw [← he',Subtype.ext hv]
  refine ⟨hu y,fun h => ?_⟩
  obtain ⟨z,hz,_⟩ := linearized_evolution 0 (hy.initial t.property.2) ⟨s.property.1,hs⟩ x.val hx
  rwa [h,← hu z hz]

end SingleControl.HigherTorus
