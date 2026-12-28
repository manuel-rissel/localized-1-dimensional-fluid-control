module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReturnDynamics

/-! # The closed return graph is the physical periodic evolution

The input and output belong to the full order-one phase. The scalar
identity passes through the ambient Sobolev closure by continuity
of the curl map. The mean-zero constraint makes curl injective on
the phase. The converse uses existence for the original graph.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff representativeField
  lift_representativeField)
open LinearizedVorticityOperator (mixed realize_mixed)
open GlobalVectorCalculus (planarCurl)
open Planar.TorusCriterion (Driven)
open Planar.FourierControl (Linearized propagates smoothPairs)
open Planar.Extras.TorusCurl (K)
open scoped ContDiff Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {S : ℝ} {F : SmoothField} {Y W : ℝ → SmoothField}
local notation "I" => Time S

local notation "E" => Planar.FourierControl.H1
variable (A : Operators S (background Y)) (hy : Driven F S Y)

/-- The same velocity evolution in the coordinates of the return rule. -/
def conjugate (b s : I) : UnitPhase →L[ℝ] UnitPhase :=
  coordinates.symm.toContinuousLinearMap.comp
    ((A.velocity.op b s).comp coordinates.toContinuousLinearMap)

theorem coordinates_conjugate (b s : I) (x : UnitPhase) :
    coordinates (conjugate A b s x) = A.velocity.op b s (coordinates x) :=
  coordinates.apply_symm_apply _

theorem conjugate_inverse (b s : I) (x : UnitPhase) :
    conjugate A s b (conjugate A b s x) = x := by
  apply coordinates.injective
  rw [coordinates_conjugate,coordinates_conjugate,A.velocity_inverse]

theorem conjugate_comp (b r s : I) (x : UnitPhase) :
    conjugate A b r (conjugate A r s x) = conjugate A b s x := by
  apply coordinates.injective
  rw [coordinates_conjugate,coordinates_conjugate,coordinates_conjugate,A.velocity_laws.comp]

private theorem transfer_strong {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X ≃L[ℝ] Z) (U : Kernel S Z) :
    Continuous (fun p : (I × I) × X =>
      (L.symm.toContinuousLinearMap.comp
        ((U.op p.1.1 p.1.2).comp L.toContinuousLinearMap)) p.2) := by
  have hc : Continuous (fun p : (I × I) × X => (p.1,L p.2)) :=
    continuous_fst.prodMk (L.continuous.comp continuous_snd)
  exact L.symm.continuous.comp (U.strong.comp hc)

theorem conjugate_strong :
    Continuous (fun p : (I × I) × UnitPhase => conjugate A p.1.1 p.1.2 p.2) :=
  transfer_strong coordinates A.velocity

theorem pair_phase {s b : ℝ} (hs : s ≤ b) {x y : E} (h : propagates Y s b x y) :
    x ∈ (strong 1).topologicalClosure ∧ y ∈ (strong 1).topologicalClosure := by
  have hc := (strong 1).isClosed_topologicalClosure
  have hp : smoothPairs Y s b ⊆
      ((strong 1).topologicalClosure : Set E) ×ˢ ((strong 1).topologicalClosure : Set E) := by
    rintro _ ⟨W,hw,h₁,h₂,rfl⟩
    exact ⟨phase_mem _ (hw.sol s (left_mem_Icc.mpr hs)) h₁,
      phase_mem _ (hw.sol b (right_mem_Icc.mpr hs)) h₂⟩
  exact closure_minimal hp (hc.prod hc) h

include hy in
theorem closed_pair_curl (s b : I) (hs : s ≤ b) {x y : E} (h : propagates Y s b x y) :
    curlMap y = A.solution (curlMap x) 0 (s,b) := by
  let L := (A.flow.transport.evolution (perturbation A.path)).op b s
  have hl (z : E) : L (curlMap z) = A.solution (curlMap z) 0 (s,b) :=
    A.flow.transport.evolution_apply _ _ _ _
  let G := {p : E × E | curlMap p.2 = L (curlMap p.1)}
  have hc : IsClosed G := isClosed_eq (curlMap.continuous.comp continuous_snd)
    (L.continuous.comp (curlMap.continuous.comp continuous_fst))
  have hi : smoothPairs Y s b ⊆ G := by
    rintro _ ⟨W,hw,hm,_,rfl⟩
    exact (smooth_orbit A hy s b hs hw hm).trans (hl _).symm
  exact (show (x,y) ∈ G from closure_minimal hi hc h).trans (hl _)

include hy in
theorem graph_identification (s b : I) (hs : s ≤ b) (x y : UnitPhase)
    (h : propagates Y s b x.val y.val) :
    coordinates y = A.velocity.op b s (coordinates x) := by
  apply H1.curl_injective
  rw [curl_coordinates,A.velocity_curl,curl_coordinates]
  exact closed_pair_curl A hy s b hs h

include hy in
/-- Characterization on the entire ambient graph, including membership
of both endpoints in the order-one phase. -/
theorem propagates_iff (s b : I) (hs : s ≤ b) (x y : E) :
    propagates Y s b x y ↔
      ∃ u : UnitPhase, u.val = x ∧ (conjugate A b s u).val = y := by
  have hsb : (s:ℝ) ≤ b := hs
  constructor
  · intro h
    obtain ⟨hx,hy'⟩ := pair_phase hsb h
    let u : UnitPhase := ⟨x,hx⟩
    let v : UnitPhase := ⟨y,hy'⟩
    refine ⟨u,rfl,?_⟩
    have he : conjugate A b s u = v := coordinates.injective
      ((coordinates_conjugate A b s u).trans (graph_identification A hy s b hs u v h).symm)
    exact congrArg Subtype.val he
  · rintro ⟨u,rfl,rfl⟩
    obtain ⟨z,hz,_⟩ := Planar.TorusCriterion.linearized_evolution (hy.initial b.property.2)
      (show (s:ℝ) ∈ Icc 0 (b:ℝ) from ⟨s.property.1,hsb⟩) u.val u.property
    let v : UnitPhase := ⟨z,(pair_phase hsb hz).2⟩
    have he : conjugate A b s u = v := coordinates.injective
      ((coordinates_conjugate A b s u).trans (graph_identification A hy s b hs u v hz).symm)
    rw [he]
    exact hz

include hy in
theorem graph_iff (s b : I) (hs : s ≤ b) (u v : H1.State) :
    propagates Y s b (coordinates.symm u).val (coordinates.symm v).val ↔
      v = A.velocity.op b s u := by
  constructor
  · intro h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      graph_identification A hy s b hs (coordinates.symm u) (coordinates.symm v) h
  · intro h
    refine (propagates_iff A hy s b hs _ _).mpr ⟨coordinates.symm u,rfl,?_⟩
    apply congrArg Subtype.val
    apply coordinates.injective
    rw [coordinates_conjugate,coordinates.apply_symm_apply,coordinates.apply_symm_apply,h]

include hy in
/-- One physical path realizes all the return graphs on its subintervals. -/
theorem driven_evolution (hS : 0 ≤ S) :
    ∃ A : Operators S (background Y), ∀ s b : I, s ≤ b → ∀ u v : H1.State,
      propagates Y s b (coordinates.symm u).val (coordinates.symm v).val ↔
        v = A.velocity.op b s u := by
  obtain ⟨A⟩ := moving_operators hS (path hy) (solenoidal hy)
  exact ⟨A,fun s b hs => graph_iff A hy s b hs⟩

end Planar.Linearised.Periodic.Return
