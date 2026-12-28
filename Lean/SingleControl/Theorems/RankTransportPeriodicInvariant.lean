module

public import SingleControl.Theorems.RankTransportSources

/-! # Linearised invariance of the periodic patch classes -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointSpatial (support spin support_spin spin_leray)
open AdjointMean (bump bump_support center center_eq mean_center support_center)
open AdjointTests (source source_mem source_support)
open AdjointStable (Preserves scaled_convection scaled_realize)
open LocalizedProjectedSpanning (Source)
open PhysicalMeanZeroDensity
open NormalizedLocalizedBump (Data)
open SmoothFamily (LocalForcingAvailable)

variable {M : Submodule ℝ periodicL2}

theorem source_div (s : Source ω) : lerayField (source s) ∈ solenoidalFields :=
  lerayField_divergence _

/-- The stationary rule applies at all signed times. Constants in
vorticity cause no difficulty since the velocity map kills them. -/
theorem periodic_vorticities (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (s : Source ω) (r : ℝ) {p : scalars} (hp : smoothImage p ∈ M) :
    smoothImage (U _ (source_div s) r p) ∈ M := by
  let Z := lerayField (source s)
  have hZ : Z ∈ solenoidalFields := source_div s
  rw [hM,U_velocity]
  let hd := solenoidalFields.smul_mem r hZ
  apply hs (r • Z) (AdjointEvolution.S _ hd (velocity p)) hd
    (scaled_convection _ _ (AdjointSpatial.self_mem hl _ (source_support s)))
    (scaled_realize _ _ (source_mem hl s))
  · rw [AdjointEvolution.S_initial _ _ _ (velocity_div _)]
    exact (hM p).mp hp
  · exact fun _ _ => AdjointEvolution.S_solenoidal _ _ _ _
  · exact AdjointEvolution.S_hasDerivAt _ _ _ (velocity_div _)
  · exact (AdjointEvolution.S_mean _ _ _ _).trans (AdjointScalar.velocity_mean _)

theorem signed_fixed (hY : Y ∈ solenoidalFields) (p : scalars) (t : ℝ) :
    HasDerivAt (fun r => smoothImage (U Y hY r p))
      (smoothImage (U Y hY t (scalarRate Y p))) t := by
  have hd : HasDerivAt (fun _ : ℝ => smoothImage p) (smoothImage 0) t := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  simpa only [zero_add] using signed_moving (q := fun _ => p) hY hd

theorem periodic_linearized (hc : IsClosed (M : Set periodicL2))
    (hM : ∀ q, smoothImage q ∈ M ↔ realize m (velocity q) ∈ E)
    (hs : Preserves m E) (hl : LocalForcingAvailable m E ω)
    (d : Data ω) (s : Source ω) (r : ℝ) {p : scalars}
    (hp : smoothImage p ∈ periodicSpace M d) :
    smoothImage (U _ (source_div s) r p) ∈ periodicSpace M d := by
  let Z := lerayField (source s)
  have hZ : Z ∈ solenoidalFields := source_div s
  let N := periodicSpace M d
  have hN : IsClosed (N : Set periodicL2) := enlarged_closed hc _
  have hm : M ≤ N := sub_enlarged _ _
  have he (q : scalars) (hq : smoothImage q ∈ N) :
      ∃ a, smoothImage (q - family d a) ∈ M := by
    obtain ⟨a,ha⟩ := mem_enlarged.mp hq
    exact ⟨a,by rw [map_sub]; exact ha⟩
  let L := fun t => N.mkQ.comp (smoothImage.comp ((U Z hZ t).comp (family d)))
  have hz (a : ℝ × ℝ) : L 0 a = 0 := by
    change N.mkQ (smoothImage (U Z hZ 0 (family d a))) = 0
    rw [U_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (range_mem M (smoothImage.comp (family d)) a)
  have hd (a : ℝ × ℝ) : ∃ b, ∀ t, HasDerivAt (fun t => L t a) (L t b) t := by
    obtain ⟨b,hb⟩ := he _ (local_rate hM hl d s a)
    refine ⟨b,fun t => ?_⟩
    have h := hm (periodic_vorticities hM hs hl s t hb)
    rw [map_sub,map_sub] at h
    have hh := N.mkQL.hasFDerivAt.comp_hasDerivAt t (signed_fixed hZ (family d a) t)
    exact hh.congr_deriv ((Submodule.Quotient.eq N).mpr h)
  obtain ⟨a,ha⟩ := he p hp
  have hh := hm (periodic_vorticities hM hs hl s r ha)
  rw [map_sub,map_sub] at hh
  have ha' : smoothImage (U _ (source_div s) r (family d a)) ∈ N :=
    (Submodule.Quotient.mk_eq_zero N).mp (finite_motion L hz hd r a)
  simpa only [sub_add_cancel] using N.add_mem hh ha'

end SingleControl.Theorems.RankTransport
