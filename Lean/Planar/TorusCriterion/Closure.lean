module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Passage

/-! # The closed graph on the full order-one space and terminal shifts -/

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

open Families ForcedSpace ForcedEvolution
open PhysicalObservations (representativeField)
open Registry (period period_pos)
open ForcedReach (FreeEndpoint)

variable {F : SmoothField} {Y : ℝ → SmoothField} {s S : ℝ}

/-- The closed solution graph in Definition 4.1 has exactly one value
on every input in the full order-one phase. -/
theorem linearized_evolution (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (x : H1) (hx : x ∈ (strong 1).topologicalClosure) :
    ∃! y, propagates Y s S x y := by
  obtain ⟨C,hC,hbound⟩ := graph_estimate hy hs
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (strong 1 : Set H1) from hx)
  have hex (n : ℕ) : ∃ y, propagates Y s S (u n) y := by
    obtain ⟨v,hv,hμ,he⟩ := (mem_strong_iff 1 _).mp (hu n)
    obtain ⟨W,_,_,hp⟩ := smooth_pair hy hs hv hμ
    exact ⟨_,he ▸ hp⟩
  choose y hy' using hex
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/(C+1)) (by positivity)
    refine ⟨N,fun n hn k hk => ?_⟩
    refine (hbound _ _ _ _ (hy' n) (hy' k)).trans_lt ?_
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp (hN n hn k hk))
  let _ : CompleteSpace H1 := TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg (1:ℕ))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hp : propagates Y s S x v :=
    isClosed_closure.mem_of_tendsto (ht.prodMk_nhds hv) (Eventually.of_forall hy')
  refine ⟨v,hp,fun w hw => ?_⟩
  have hh := hbound _ _ _ _ hw hp
  simpa using hh

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}

def spanFamily (g : ι → SmoothField) := Submodule.span ℝ (Set.range g)

omit [Fintype ι] in
theorem phase_span (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0) :
    spanFamily g ≤ (strong 1).comap (realize 1) := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  exact (mem_strong_iff 1 _).mpr ⟨g i,hg i,hz i,rfl⟩

/-- Locally saturating families allow every smooth terminal shift at
order one, uniformly for compact parameter spaces. -/
theorem jumps (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g))
    {ν T : ℝ} {f : ℝ → Registry.L2} (hν : 0 < ν) (hT : 0 < T)
    (hf : ∃ F, ForceCost.Approx 1 T f F) (he : FreeEndpoint 1 ν T f) :
    FiniteControls.LastJump (fun i => representativeField (g i)) 1 ν T f he := by
  intro K _ _ _ b V
  let G := fun i => representativeField (g i)
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  let Q := ForceCost.Q 1 f (ForcedStability.forceCost 1 (ν/period^2))
  let e := FiniteControls.evolution K G 1 ν T f he
  have H : Model e hν' D Q := FiniteControls.model he K le_rfl hν hT hf G D
  have ha : admissible (spanFamily g) (ambient e H.idle) := by
    refine ⟨Submodule.span_le.mpr ?_,isClosed_ambient _ _,periodic_euler_return hν' H⟩
    rintro _ ⟨i,rfl⟩
    exact FiniteControls.index_mem he le_rfl hν hf H.idle i (hg i) (hz i) rfl
  have hle : generated (spanFamily g) ≤ ambient e H.idle :=
    sInf_le (s := {A | admissible (spanFamily g) A}) ha
  have h : strong 1 ≤ ambient e H.idle := (strong_le_generated (phase_span hg hz) hs).trans hle
  exact jump_relates e H.idle (ContinuousLinearMap.compLeftContinuous ℝ K (direction 1) V)
    (fun p => (V p).property.1) (fun p => h (V p).property) _

end Planar.TorusCriterion
