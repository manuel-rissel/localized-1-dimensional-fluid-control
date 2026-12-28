module
public import SingleControl.EnergyTorusClosure
public import SingleControl.EnergyTorusGraph
public import Planar.FixedMean.Control

/-!
# Return stability of available torus translations in both orders

Each compact parameter space has its own evolution relation. We first
derive the whole smooth mean-zero space in each of these relations.
The same smooth increment is thus available for every parameter space.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Periodic Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.PhysicalObservations (realization realization_realize strong mem_strong_iff
  representativeField)
open Planar.ContinuousControls (evolution)
open Planar.TorusCriterion (restrict_linear spanFamily)
open Families ForcedSpace
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000
variable {ν T : ℝ} {f : ℝ → L2} {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {m : ℕ} {k : Forcing}

theorem stable (hm : m ≤ 1) (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (he : FreeEndpoint 1 ν T f)
    {ν' : ℝ} {D : SmoothFreeEvolution.Data ν'} {Q : ℝ → ℝ} (hν' : 0 < ν')
    (H : Model (evolution K G 1 ν T f he) hν' D Q) :
    Stable m k (closed hm (evolution K G 1 ν T f he) H.idle) := by
  intro S hS Y F h h₀ h₁ hF s hs x y hp hx
  let e := evolution K G 1 ν T f he
  let A := ambient e H.idle
  have hd := driven h
  have hstart : realize 1 (Y 0) ∈ A := ambient_of_closed hm hν hf hr he H.idle
    (h.motion.sol 0 (left_mem_Icc.mpr hS.le)) (h.mean 0 (left_mem_Icc.mpr hS.le)) h₀
  have hend : realize 1 (Y S) ∈ A := ambient_of_closed hm hν hf hr he H.idle
    (h.motion.sol S (right_mem_Icc.mpr hS.le)) (h.mean S (right_mem_Icc.mpr hS.le)) h₁
  have hforce (t) (ht : t ∈ Icc 0 S) : realize 1 (PhysicalForcedReference.field (bundle h) t) ∈ A :=
    ambient_of_closed hm hν hf hr he H.idle (h.force t ht).1 (h.force t ht).2 (hF t ht)
  obtain ⟨C,hC,hbound⟩ := graph_estimate m hd hs
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.le
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (((availableSubmodule e H.idle).map (reduce hm).toLinearMap) :
      Set (Sobolev (m:ℝ))) from hx) (ε/(C+1)) (by positivity)
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨u,hu,hμ,huv⟩ := (mem_strong_iff 1 _).mp v.property
  have hv' : realize 1 u ∈ A := by rw [huv]; exact (mem_ambient_iff e H.idle v).mpr hv
  obtain ⟨W,hw,hi,hp'⟩ := smooth_pair m hd hs hu hμ
  refine ⟨realize m (W S),?_,?_⟩
  · have hstart' : realize 1 (W (s+0)) ∈ A := by rw [add_zero,hi]; exact hv'
    have hh := forced_mem hν' le_rfl H hs.1 hs.2 hd hforce hstart hend (restrict_linear hw) hstart'
    rw [add_sub_cancel] at hh
    exact mem_closed hm H.idle (hw.sol _ (right_mem_Icc.mpr hs.2))
      ((mean_transport hd hs hw).trans (by rw [hi,hμ])) hh
  · refine (hbound _ _ _ _ hp hp').trans_lt ?_
    rw [← reduced hm huv.symm,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hxz)

variable {g : ι → SmoothField}

theorem all_available (hm : m ≤ 1) (hν : 0 < ν) (hT : 0 < T) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (he : FreeEndpoint 1 ν T f)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hl : Local m (space m k (spanFamily g))) (v : strong 1) :
    Available (evolution K (fun i => representativeField (g i)) 1 ν T f he) v := by
  let G := fun i => representativeField (g i)
  let e := evolution K G 1 ν T f he
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  have ha := order_one_approx hf hr
  have H := Planar.ContinuousControls.model he K le_rfl hν hT ha G D
  have hle : space m k (spanFamily g) ≤ closed hm e H.idle := by
    refine minimal ⟨Submodule.span_le.mpr ?_,isClosed_closure,stable hm hν hf hr he hν' H⟩
    rintro _ ⟨i,rfl⟩
    exact mem_closed hm H.idle (hg i) (hz i)
      (Planar.ContinuousControls.index_mem he le_rfl hν ha H.idle i (hg i) (hz i) rfl)
  rw [(theorem_4_2_torus g hg hz m hm k).mp hl] at hle
  apply (mem_ambient_iff _ H.idle v).mp
  obtain ⟨u,hu,hμ,huv⟩ := (mem_strong_iff 1 _).mp v.property
  rw [← huv]
  exact ambient_of_closed hm hν hf hr he H.idle hu hμ
    (hle ((strong m).le_topologicalClosure ((mem_strong_iff _ _).mpr ⟨u,hu,hμ,rfl⟩)))

theorem available_eq (hm : m ≤ 1) (A : Planar.FixedMean.Data (fun i => representativeField (g i)) ν T f)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hl : Local m (space m k (spanFamily g))) (x : L2) :
    A.available x = Planar.FixedMean.zeroPhase := by
  refine le_antisymm (fun _ h => h.1) ?_
  intro u hu
  apply A.space_available x u
  apply A.full_le x
  have hle : strong 1 ≤ Planar.ContinuousControls.space A.visc A.time
      (order_one_approx A.force A.real) (OrderOne.free_endpoint A.visc A.force A.real)
      (fun i => representativeField (g i)) := by
    intro v hv
    apply (Planar.ContinuousControls.mem_space _ _ _ _ _ ⟨v,hv⟩).mpr
    intro K _ _
    exact all_available hm A.visc A.time A.force A.real _ hg hz hl ⟨v,hv⟩
  exact (Submodule.topologicalClosure_minimal _ hle isClosed_closure)
    ((Planar.FixedMean.mem_zeroPhase_iff u).mp hu)

end SingleControl.Energy.Torus
