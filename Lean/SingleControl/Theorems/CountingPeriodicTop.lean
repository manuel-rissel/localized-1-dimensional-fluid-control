module

public import SingleControl.Theorems.CountingConstant
public import ControlFoundations.DistributionScalarGroup

/-! # Vanishing of the periodic annihilator and reconstruction of every velocity -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open Planar.Interior
open RealSmoothSobolev (SmoothField realize)
open AdjointScalar (scalars encode velocity velocity_unique mean_curl)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong mem_strong_iff)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}

/-- The smooth scalar tests are dense by construction of the real subspace. -/
theorem dense_scalars : DenseRange smoothImage := by
  have hd := (denseRange_inclusion_iff ((realize 0).comp encode).range.le_topologicalClosure).mpr
    (fun _ h => h)
  apply hd.mono
  rintro _ ⟨⟨_,q,rfl⟩,rfl⟩
  exact ⟨q,rfl⟩

theorem periodic_smooth (hm : m ≤ 1) (q : scalars) :
    smoothImage q ∈ periodicVorticities hm E ↔ realize m (velocity q) ∈ E := by
  have he : inverseCurl (smoothImage q) = realize 1 (velocity q) :=
    (RealBiotSavart.realize_field 0 (encode q)).symm
  rw [periodicVorticities,Submodule.mem_comap,ContinuousLinearMap.coe_coe,he,realize_mem_lifted]

/-- The harmonic mode is killed by inverse curl and so belongs to M. -/
theorem constant_member (hm : m ≤ 1) (a : ℝ) :
    smoothImage (DistributionScalarGroup.constant a) ∈ periodicVorticities hm E := by
  rw [periodic_smooth,DistributionScalarGroup.velocity_constant,map_zero]
  exact E.zero_mem

theorem periodic_annihilator (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (he : (exceptionalTorus E).Finite) {L : periodicL2 →L[ℝ] ℝ}
    (hL : ∀ f ∈ periodicVorticities hm E, L f = 0) (f : periodicL2) : L f = 0 := by
  obtain ⟨p,hp⟩ := global_density hm hc hL he
  have hz := hL _ (constant_member hm 1)
  rw [density_mean hp,DistributionScalarGroup.mean_constant,mul_one] at hz
  refine dense_scalars.induction_on f (isClosed_eq L.continuous continuous_const) ?_
  intro q
  rw [density_mean hp,hz,zero_mul]

/-- Local saturation away from finitely many points yields M = L², including
the constant mode, by the distributional argument on the lifted plane. -/
theorem periodic_top (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (he : (exceptionalTorus E).Finite) : periodicVorticities hm E = ⊤ := by
  apply top_unique
  intro f _
  have hclosed : IsClosed (periodicVorticities hm E : Set periodicL2) :=
    (closed_lifted hc hm).preimage inverseCurl.continuous
  apply (Separation.mem_iff_all_annihilators_vanish _ hclosed f).mpr
  exact fun _ hL => periodic_annihilator hm hc he hL f

theorem periodic_reconstruction (hm : m ≤ 1) (ht : periodicVorticities hm E = ⊤) :
    strong m ≤ E := by
  intro v hv
  obtain ⟨u,hu,hμ,rfl⟩ := (mem_strong_iff _ _).mp hv
  have he : u = velocity (AdjointScalar.curl u) :=
    velocity_unique _ _ hu hμ (fun x => by rw [mean_curl,sub_zero]; rfl)
  rw [he,← periodic_smooth hm,ht]
  exact Submodule.mem_top

/-- The full periodic counting step, starting from global finite codimension. -/
theorem periodic (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    [Module.Finite ℝ (periodicL2 ⧸ periodicVorticities hm E)] :
    periodicVorticities hm E = ⊤ ∧ (strong m).topologicalClosure ≤ E := by
  have ht := periodic_top hm hc (torus_count hm hc hs hz).1
  exact ⟨ht,Submodule.topologicalClosure_minimal _ (periodic_reconstruction hm ht) hc⟩

end SingleControl.Counting
