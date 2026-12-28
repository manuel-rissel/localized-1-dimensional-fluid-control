module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Model
public import Planar.TorusCriterion.Closure
public import Planar.Linearised.Torus.ReturnRule

/-! # Euler returns after quantifying over the parameter space

Take the closure of the available increments only after requiring the availability condition on every compact
metric space. For a smooth input the propagated smooth field is the same
for every parameter space. This permits passage to the closure without
interchanging an intersection and a closure.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open Planar.TorusCriterion PhysicalPhaseSpace PhysicalMean
open RealSmoothSobolev (SmoothField realize)
open PhysicalObservations (strong mem_strong_iff representativeField)
open Registry (period period_pos)
open Families ForcedSpace ForcedEvolution
open ForcedReach (FreeEndpoint)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {ν T : ℝ} {f : ℝ → Registry.L2}
  (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx 1 T f F)
  (he : FreeEndpoint 1 ν T f) (G : ι → C(Registry.Torus, Registry.Plane))

include hν hT hf in
private theorem idle_for (K : Type) [MetricSpace K] [CompactSpace K] :
    ∀ U, (evolution K G 1 ν T f he).Relates U U :=
  (model he K le_rfl hν hT hf G
    (ConstructedSmoothEvolution.freeData _ (div_pos hν (sq_pos_of_pos period_pos)))).idle

def directions : Submodule ℝ (strong 1) where
  carrier := {d | ∀ (K : Type) [MetricSpace K] [CompactSpace K],
    Available (evolution K G 1 ν T f he) d}
  zero_mem' := by
    intro K _ _
    exact (availableSubmodule _ (idle_for hν hT hf he G K)).zero_mem
  add_mem' := fun hx hy K _ _ => (hx K).add (hy K)
  smul_mem' := fun c _ hx K _ _ => (hx K).smul c

/-- The order-one closure with the force, viscosity and total time fixed. -/
def space : Submodule ℝ H1 :=
  ((directions hν hT hf he G).map (strong 1).subtype).topologicalClosure

/-- The sequential test permits a different compact time support for each
interval, shared across the whole family on that interval. -/
theorem directions_iff (d : strong 1) :
    d ∈ directions hν hT hf he G ↔
      ∀ (K : Type) [MetricSpace K] [CompactSpace K], ∀ (U : C(K,phase 1)) (a : C(K,ℝ)),
        (evolution K G 1 ν T f he).Sequential U
          (U + a • ContinuousMap.const K (direction 1 d)) := by
  constructor
  · intro h K _ _ U a
    exact Evolution.sequential_of_relates _ (h K U a)
  · intro h K _ _ U a
    exact Evolution.relates_of_sequential _ (h K U a)

theorem space_le (K : Type) [MetricSpace K] [CompactSpace K]
    (hid : ∀ U, (evolution K G 1 ν T f he).Relates U U) :
    space hν hT hf he G ≤ ambient (evolution K G 1 ν T f he) hid := by
  apply Submodule.topologicalClosure_minimal _ _ (isClosed_ambient _ hid)
  rintro _ ⟨d,h,rfl⟩
  exact (mem_ambient_iff _ hid d).mpr (h K)

theorem mem_space (d : strong 1) :
    d.val ∈ space hν hT hf he G ↔ d ∈ directions hν hT hf he G := by
  constructor
  · intro h K _ _
    have hid := idle_for hν hT hf he G K
    exact (mem_ambient_iff _ hid d).mp (space_le hν hT hf he G K hid h)
  · exact fun h => subset_closure (show d.val ∈
      ((directions hν hT hf he G).map (strong 1).subtype : Set H1) from ⟨d,h,rfl⟩)

theorem periodic_euler_return (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx 1 T f F)
    (he : FreeEndpoint 1 ν T f) (G : ι → C(Registry.Torus, Registry.Plane)) :
    Returns (space hν hT hf he G) := by
  intro S hS F Y hg hm hy hy₀ h0 he' hF s hs x y hp hx
  have hd := driven hg hy
  obtain ⟨C,hC,hbound⟩ := graph_estimate hd hs
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (((directions hν hT hf he G).map (strong 1).subtype) : Set H1) from hx)
    (ε/(C+1)) (by positivity)
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨u,hu,hμ,huv⟩ := (mem_strong_iff 1 _).mp v.property
  obtain ⟨W,hw,hi,hp'⟩ := smooth_pair hd hs hu hμ
  refine ⟨realize 1 (W S),?_,?_⟩
  · have hμ' : physicalMean (W S) = 0 := by rw [mean_transport hd hs hw,hi,hμ]
    let w : strong 1 := ⟨realize 1 (W S),(mem_strong_iff 1 _).mpr
      ⟨W S,hw.sol S (right_mem_Icc.mpr hs.2),hμ',rfl⟩⟩
    refine ⟨w,?_,rfl⟩
    intro K _ _
    let hν' := div_pos hν (sq_pos_of_pos period_pos)
    have H := model he K le_rfl hν hT hf G (ConstructedSmoothEvolution.freeData _ hν')
    have hle := space_le hν hT hf he G K H.idle
    apply (mem_ambient_iff _ H.idle w).mp
    apply TorusCriterion.periodic_euler_return hν' H S hS F Y hg hm hy hy₀
      (hle h0) (hle he') (hle hF) s hs _ _ hp'
    rw [huv]
    exact (mem_ambient_iff _ H.idle v).mpr (hv K)
  · refine (hbound _ _ _ _ hp hp').trans_lt ?_
    rw [huv,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hxz)

theorem physical_periodic_euler_return :
    Linearised.Periodic.Return.PhysicalReturns (space hν hT hf he G) :=
  (Linearised.Periodic.Return.returns_iff _).mp (periodic_euler_return hν hT hf he G)

theorem admissible_space (g : ι → SmoothField) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) :
    admissible (spanFamily g) (space hν hT hf he (fun i => representativeField (g i))) := by
  refine ⟨Submodule.span_le.mpr ?_,isClosed_closure,periodic_euler_return hν hT hf he _⟩
  rintro _ ⟨i,rfl⟩
  let d : strong 1 := ⟨realize 1 (g i),(mem_strong_iff 1 _).mpr ⟨g i,hg i,hz i,rfl⟩⟩
  apply (mem_space hν hT hf he _ d).mpr
  intro K _ _
  have hid := idle_for hν hT hf he (fun j => representativeField (g j)) K
  exact (mem_ambient_iff _ hid d).mp (index_mem he le_rfl hν hf hid i (hg i) (hz i) rfl)

end Planar.ContinuousControls
