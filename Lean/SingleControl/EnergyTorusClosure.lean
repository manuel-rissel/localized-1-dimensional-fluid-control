module
public import SingleControl.EnergyTorusGap

/-! # Torus availability is closed in the weaker velocity topology -/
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
open ControlFoundations.PhysicalObservations (realization realization_realize strong mem_strong_iff)
open ControlFoundations.TerminalSmoothing (EnergyShift energyShift_of_relates)
open Planar.ContinuousControls (evolution)
open PhysicalSobolevLowering (lowerNat lowerNat_realize)
open Families ForcedSpace
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000
variable {ν T : ℝ} {f : ℝ → L2} {K : Type} [TopologicalSpace K] [CompactSpace K]
  {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {m : ℕ} {e : Evolution C(K,phase 1)}

def reduce (hm : m ≤ 1) : strong 1 →L[ℝ] Sobolev (m:ℝ) :=
  ((lowerNat m 1 hm).restrictScalars ℝ).comp (strong 1).subtypeL

theorem reduced {d : strong 1} {v : SmoothField} (hm : m ≤ 1) (hv : d.val = realize 1 v) :
    reduce hm d = realize m v := by
  change lowerNat m 1 hm d.val = _
  rw [hv,lowerNat_realize]

theorem physical (hm : m ≤ 1) (d : strong 1) :
    realization m (reduce hm d) = realization 1 d.val := by
  obtain ⟨v,_,_,hv⟩ := (mem_strong_iff _ _).mp d.property
  rw [reduced hm hv.symm,← hv,realization_realize,realization_realize]

def closed (hm : m ≤ 1) (e : Evolution C(K,phase 1)) (hid : ∀ U, e.Relates U U) :
    Submodule ℝ (Sobolev (m:ℝ)) :=
  ((availableSubmodule e hid).map (reduce hm).toLinearMap).topologicalClosure

theorem mem_closed (hm : m ≤ 1) (hid : ∀ U, e.Relates U U)
    {v : SmoothField} (hv : v ∈ solenoidalFields) (hz : physicalMean v = 0)
    (ha : realize 1 v ∈ ambient e hid) : realize m v ∈ closed hm e hid := by
  let d : strong 1 := ⟨realize 1 v,(mem_strong_iff _ _).mpr ⟨v,hv,hz,rfl⟩⟩
  exact subset_closure ⟨d,(mem_ambient_iff _ hid d).mp ha,reduced hm (show d.val = realize 1 v from rfl)⟩

theorem shift (hm : m ≤ 1) (hid : ∀ U, e.Relates U U)
    (d : strong 1) (hd : reduce hm d ∈ closed hm e hid) (a : C(K,ℝ)) (U : C(K,phase 1)) :
    EnergyShift e U (U + a • ContinuousMap.const K (direction 1 d)) := by
  intro ε hε
  let F : Sobolev (m:ℝ) → C(K,L2) := fun x => a • ContinuousMap.const K (realization m x)
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (a.continuous.comp continuous_snd).smul ((realization m).continuous.comp continuous_fst)
  obtain ⟨δ,hδ,hF⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := reduce hm d))
    (ε/2) (half_pos hε)
  obtain ⟨_,⟨w,hw,rfl⟩,hwd⟩ := Metric.mem_closure_iff.mp
    (show reduce hm d ∈ closure (((availableSubmodule e hid).map (reduce hm).toLinearMap :
      Submodule ℝ (Sobolev (m:ℝ))) : Set (Sobolev (m:ℝ))) from hd) δ hδ
  have hnear := (ContinuousMap.dist_lt_iff (half_pos hε)).mp (hF (by rw [dist_comm]; exact hwd : dist (reduce hm w) (reduce hm d) < δ))
  obtain ⟨r,hr,h⟩ := energyShift_of_relates ((show Available e w from hw) U a) _ (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro t s ht hs hts hlen X hX
  obtain ⟨Y,hY,herr⟩ := h t s ht hs hts hlen X hX
  refine ⟨Y,hY,fun p => ?_⟩
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (herr p) ?_).trans_eq (add_halves ε))
  change dist (realization 1 ((U p).val + a p • w.val))
    (realization 1 ((U p).val + a p • d.val)) < ε/2
  rw [map_add,map_add,map_smul,map_smul,dist_add_left,← physical hm,← physical hm]
  exact hnear p

theorem ambient_of_closed (hm : m ≤ 1) (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) (he : FreeEndpoint 1 ν T f)
    (hid : ∀ U, (evolution K G 1 ν T f he).Relates U U)
    {v : SmoothField} (hv : v ∈ solenoidalFields) (hz : physicalMean v = 0)
    (h : realize m v ∈ closed hm (evolution K G 1 ν T f he) hid) :
    realize 1 v ∈ ambient (evolution K G 1 ν T f he) hid := by
  let d : strong 1 := ⟨realize 1 v,(mem_strong_iff _ _).mpr ⟨v,hv,hz,rfl⟩⟩
  apply (mem_ambient_iff _ hid d).mpr
  intro U a
  have h' : reduce hm d ∈ closed hm (evolution K G 1 ν T f he) hid := by
    rwa [reduced hm (show d.val = realize 1 v from rfl)]
  exact coast hν hf hr he _ (shift hm hid d h' a) U

end SingleControl.Energy.Torus
