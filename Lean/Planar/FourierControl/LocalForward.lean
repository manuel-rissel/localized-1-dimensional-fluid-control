module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Euler

/-! # Local saturation via the actual linearized Euler propagator -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointEvolution
open PhysicalMeanZeroDensity (meanPlane meanPlane_continuous meanPlane_realize)
open PhysicalControlReachability (rhs)

/-- The smallest invariant space really lies in the closed, divergence-free
zero-mean phase, even though the intersection uses ambient submodules. -/
theorem generated_le_phase {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1)) :
    generated H ≤ (strong 1).topologicalClosure := by
  apply sInf_le (s := {A | admissible H A})
  refine ⟨hH.trans (Submodule.comap_mono (strong 1).le_topologicalClosure),
    (strong 1).isClosed_topologicalClosure,?_⟩
  intro T _ _ Y _ _ _ _ _ _ _ s hs x y hp _
  have he : y ∈ closure (strong 1 : Set H1) := by
    apply closure_minimal (s := smoothPairs Y s T)
      (t := Prod.snd ⁻¹' closure (strong 1 : Set H1)) _ (isClosed_closure.preimage continuous_snd) hp
    rintro _ ⟨W,hw,_,hz,rfl⟩
    exact subset_closure ((mem_strong_iff 1 _).mpr
      ⟨W T,hw.sol T (right_mem_Icc.mpr hs.2),hz,rfl⟩)
  exact he

theorem generated_mean {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (v : SmoothField) (hv : realize 1 v ∈ generated H) : physicalMean v = 0 := by
  rw [← meanPlane_realize 1 v]
  apply closure_minimal (s := (strong 1 : Set H1)) (t := {z | meanPlane 1 z = 0}) _
    (isClosed_eq (meanPlane_continuous 1) continuous_const) (generated_le_phase hH hv)
  intro z hz
  obtain ⟨v,_,hm,rfl⟩ := (mem_strong_iff 1 _).mp hz
  exact (meanPlane_realize 1 v).trans hm

theorem stationary (u : SmoothField) (hu : u ∈ solenoidalFields) (T : ℝ) :
    Motion 0 T (fun _ => u) (fun _ => B u) := by
  refine ⟨fun _ _ => hu,?_⟩
  intro m t _
  rw [rhs,PhysicalPhaseSpace.projection_realize m _ (B_sol u),realize_B,zero_smul,sub_zero,sub_self]
  exact hasDerivAt_const _ _

variable {A : Submodule ℝ H1}

theorem stationary_return (h : Returns A)
    (u : SmoothField) (hu : u ∈ solenoidalFields) (hμ : physicalMean u = 0)
    (hB : realize 1 (B u) ∈ A) (ha : realize 1 u ∈ A) {t : ℝ} (ht : 0 < t)
    {W : ℝ → SmoothField} (hw : Linearized (fun _ => u) 0 t W)
    (h0 : physicalMean (W 0) = 0) (he : physicalMean (W t) = 0)
    (hv : realize 1 (W 0) ∈ A) : realize 1 (W t) ∈ A :=
  h t ht _ _ (B_sol u) (B_mean hu) (stationary u hu t) (fun _ _ => hμ) ha ha hB 0
    (left_mem_Icc.mpr ht.le) _ _ (subset_closure ⟨W,hw,h0,he,rfl⟩) hv

theorem mixed_of_returns (hc : IsClosed (A : Set H1)) (h : Returns A)
    (hmean : ∀ v : SmoothField, realize 1 v ∈ A → physicalMean v = 0) :
    ScalarForcing.MixedClosure (m := 1) A := by
  intro u v hu hv hB hau hav
  rw [← realize_B] at hB
  have hd := S_hasDerivAt u hu v hv 1 0 (left_mem_Icc.mpr zero_le_one)
  rw [S_initial u hu v hv] at hd
  rw [← neg_mem_iff]
  apply hc.mem_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simp only [zero_add]
  apply A.smul_mem
  apply A.sub_mem
  · refine stationary_return h u hu (hmean _ hau) hB hau ht.1 ?_ ?_ ?_ ?_
    · exact ⟨fun s _ => S_solenoidal u hu v s,
        fun m s hs => S_hasDerivAt u hu v hv m s (Icc_subset_Icc_right ht.2 hs)⟩
    · rw [S_initial u hu v hv]
      exact hmean v hav
    · rw [S_mean]
      exact hmean v hav
    · rwa [S_initial u hu v hv]
  · rwa [S_initial u hu v hv]

theorem hull_strong (Z : Set Freq) : Modes.hull phases Z ≤ (strong 1).comap (realize 1) := by
  apply Submodule.span_le.mpr
  rintro u ⟨k,hk,hu⟩
  have h (b : Bool) := (mem_strong_iff 1 (realize 1 (mode k b))).mpr
    ⟨_,sol k b,mean_zero k b,rfl⟩
  rcases hu with rfl | rfl
  · exact h false
  · exact h true

theorem local_of_lattice {Z : Set Freq} (hz : ∀ k ∈ Z, k ≠ 0) (h : Lattice Z) :
    LocallySaturating (Modes.hull phases Z) := by
  obtain ⟨hs,hc,hr⟩ := generated_admissible (Modes.hull phases Z)
  exact local_of_strong (generation hz h 1 hc
    (mixed_of_returns hc hr (generated_mean (hull_strong Z))) hs)

end Planar.FourierControl
