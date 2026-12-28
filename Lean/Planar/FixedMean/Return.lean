module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Availability
public import Planar.Linearised.Torus.PointMotion

/-! # The periodic Euler return argument for the closed space of fixed-mean increments

Apply the Euler return estimate to each parameter space. On smooth
inputs the propagated smooth representative is common to all of them.
Only then take the limit in the graph of the physical propagator.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean.Data

open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open Planar.TorusCriterion PhysicalPhaseSpace PhysicalMean
open RealSmoothSobolev (SmoothField realize)
open PhysicalObservations (strong mem_strong_iff representativeField)
open Registry (period period_pos L2)
open Families ForcedSpace ForcedEvolution
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {G : ι → C(Registry.Torus,Registry.Plane)}
  {ν T : ℝ} {f : ℝ → L2} (D : Data G ν T f) (x : L2)

theorem periodic_euler_return : Returns (D.space x) := by
  intro S hS F Y hg hm hy hy₀ h0 he hF s hs u y hp hu
  have hd := driven hg hy
  obtain ⟨C,hC,hbound⟩ := graph_estimate hd hs
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz,huz⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (((D.directions x).map (strong 1).subtype) : Set H1) from hu)
    (ε/(C+1)) (by positivity)
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨q,hq,hμ,hqv⟩ := (mem_strong_iff 1 _).mp v.property
  obtain ⟨W,hw,hi,hp'⟩ := smooth_pair hd hs hq hμ
  refine ⟨realize 1 (W S),?_,?_⟩
  · have hμ' : physicalMean (W S) = 0 := by rw [mean_transport hd hs hw,hi,hμ]
    let w : strong 1 := ⟨realize 1 (W S),(mem_strong_iff 1 _).mpr
      ⟨W S,hw.sol S (right_mem_Icc.mpr hs.2),hμ',rfl⟩⟩
    refine ⟨w,(D.directions_iff x w).mpr ?_,rfl⟩
    intro K _ _
    let hν' := div_pos D.visc (sq_pos_of_pos period_pos)
    have H := D.model x K (ConstructedSmoothEvolution.freeData _ hν')
    have hle := D.space_le x K H.idle
    apply (mem_ambient_iff _ H.idle w).mp
    apply TorusCriterion.periodic_euler_return hν' H S hS F Y hg hm hy hy₀
      (hle h0) (hle he) (hle hF) s hs _ _ hp'
    rw [hqv]
    exact hle ((D.mem_space x v).mpr hv)
  · refine (hbound _ _ _ _ hp hp').trans_lt ?_
    rw [hqv,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp huz)

theorem physical_periodic_euler_return :
    Linearised.Periodic.Return.PhysicalReturns (D.space x) :=
  (Linearised.Periodic.Return.returns_iff _).mp (D.periodic_euler_return x)

theorem slab_periodic_euler_return : SlabReturns (D.space x) :=
  (returns_iff_slab _).mp (D.periodic_euler_return x)

variable {g : ι → SmoothField} (A : Data (fun i => representativeField (g i)) ν T f)

theorem profiles_le (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0) :
    spanFamily g ≤ (A.space x).comap (realize 1) := by
  have H := ContinuousControls.admissible_space A.visc A.time
    (Periodic.order_one_approx A.force A.real)
    (Periodic.OrderOne.free_endpoint A.visc A.force A.real) g hg hz
  exact H.1.trans (Submodule.comap_mono (A.full_le x))

theorem admissible_space (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) :
    admissible (spanFamily g) (A.space x) :=
  ⟨A.profiles_le x hg hz,isClosed_closure,A.periodic_euler_return x⟩

theorem generated_le (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0) :
    generated (spanFamily g) ≤ A.space x :=
  sInf_le (s := {L | admissible (spanFamily g) L}) (A.admissible_space x hg hz)

end Planar.FixedMean.Data
