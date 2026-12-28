module

public import SingleControl.Theorems.RankTransportPeriodicCover
public import SingleControl.Theorems.Counting

/-! # Periodic exhaustion and the disjoint-disk argument -/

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

open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open PhysicalObservations (strong)
open Counting (inverseCurl exceptionalTorus)
variable {k : Energy.Forcing}

/-- The two patch classes exhaust the scalar quotient. The zeroth
Fourier coefficient is harmless because inverse curl kills constants. -/
theorem periodic_exhaustion (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    ∃ (O : Set Torus) (d : Data O), IsOpen O ∧ O.Nonempty ∧
      periodicSpace (periodicVorticities hm E) d = ⊤ := by
  let M := periodicVorticities hm E
  have hc' := closed_lifted hc hm
  have he := realize_mem_lifted (A := E) hm
  have hz' (v : SmoothField) (hv : realize 1 v ∈ lifted E hm) := hz v ((he v).mp hv)
  obtain ⟨z,r,hp,_,hl⟩ := hl
  obtain ⟨O,ho,hn,h⟩ := Planar.TorusCriterion.local_sources hc' (hs.pull hm) hz' (z := z) hp
    (fun u hu hU => (he _).mpr (hl u hu hU))
  let d := NormalizedLocalizedBump.ofOpen ho hn
  have hcM : IsClosed (M : Set periodicL2) := hc'.preimage inverseCurl.continuous
  have hM (q : scalars) : smoothImage q ∈ M ↔ realize 1 (velocity q) ∈ lifted E hm :=
    (periodic_smooth hm q).trans (he _).symm
  refine ⟨O,d,ho,hn,eq_top_iff.mpr ?_⟩
  intro f _
  have hcN : IsClosed (periodicSpace M d : Set periodicL2) := enlarged_closed hcM _
  refine Counting.dense_scalars.induction_on f hcN ?_
  intro q
  have hq := periodic_cover hcM hM (Planar.TorusCriterion.preserves (hs.pull hm) hz')
    h ho hn d (velocity q)
  have heq := Counting.scalar_class (E := E) hm q
  change M.mkQ (smoothImage q) ∈ (M.mkQ.comp (smoothImage.comp (family d))).range
  rw [heq]
  exact hq

theorem periodic_rank (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    let M := periodicVorticities hm E
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ Module.finrank ℝ (periodicL2 ⧸ M) ≤ 2 := by
  intro M
  obtain ⟨O,d,_,_,he⟩ := periodic_exhaustion hm hc hs hz hl
  let L := M.mkQ.comp (smoothImage.comp (family d))
  have ht : Function.Surjective L := by
    intro x
    obtain ⟨f,rfl⟩ := M.mkQ_surjective x
    change f ∈ periodicSpace (periodicVorticities hm E) d
    rw [he]
    exact Submodule.mem_top
  exact ⟨Module.Finite.of_surjective L ht,by simpa [Module.finrank_prod]
    using LinearMap.finrank_le_finrank_of_surjective ht⟩

/-- The primal quotient bound suffices for the count, polynomial rigidity
on the lift, and the resulting saturation in both periodic topologies. -/
theorem torus (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Energy.Torus.Local m E) :
    let M := periodicVorticities hm E
    let r := Module.finrank ℝ (periodicL2 ⧸ M)
    Module.Finite ℝ (periodicL2 ⧸ M) ∧ r ≤ 4 ∧
      (exceptionalTorus E).Finite ∧ (exceptionalTorus E).ncard ≤ 2*r ∧
      M = ⊤ ∧ (strong m).topologicalClosure ≤ E := by
  obtain ⟨hf,hr⟩ := periodic_rank hm hc hs hz hl
  obtain ⟨he,hn⟩ := Counting.torus_count hm hc hs hz
  exact ⟨hf,hr.trans (by decide),he,hn,Counting.periodic hm hc hs hz⟩

end SingleControl.Theorems.RankTransport
