module

public import SingleControl.Theorems.CountingPoints
public import SingleControl.TorusStressMoments

/-! # Periodic reconstruction for the two inputs and their mixed interaction -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis ControlFoundations Planar.TorusCriterion
open Planar.FourierControl hiding disk Supported admissible
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted)
open Planar.Interior Shifts TwoDisk
open TorusStress (recoverL2 recover_test admissible Convections)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff planarCurl_tsupport_subset)
open LinearizedVorticityOperator (mixed_divergence mixed_mean_zero)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed

variable {O : Set P} {u v : P → P} {b : P → ℝ} {U : SmoothField}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}

/-- The smooth scalar represents one and only one L² class on the chart,
and the periodic Biot–Savart inverse gives its mean-free velocity. -/
theorem periodic_member (ho : Flat O) (hm : m ≤ 1)
    (hu : U ∈ solenoidalFields) (hμ : physicalMean U = 0)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hi : tsupport b ⊆ O)
    (he : (AdjointScalar.curl U).val = Periodization.periodize 1 b) :
    Member (admissible ho hm E) b ↔ realize m U ∈ E := by
  have hl : MemLp b 2 (volume.restrict O) := hb.continuous.memLp_of_hasCompactSupport hc
  have hr : LocalizedBoundary.Represents (hl.toLp b) b := ⟨hb,hc,hi,hl.coeFn_toLp.symm⟩
  let q : TestSpace O := ⟨hl.toLp b,b,hr⟩
  have hq := recovered ho q hu hμ (by rw [(representative_represents q).unique hr,he])
  rw [member_iff hl.coeFn_toLp,← LinearMap.mem_ker,Submodule.ker_mkQ,
    admissible,Submodule.mem_comap,ContinuousLinearMap.coe_coe]
  change recoverL2 ho q.val ∈ lifted E hm ↔ _
  rw [recover_test,hq,realize_mem_lifted]

theorem periodic_curl (ho : Flat O) (hm : m ≤ 1) (hu : Supported O u) :
    Member (admissible ho hm E) (planarCurl u) ↔ realize m (wrap hu) ∈ E := by
  have h := planarCurl_tsupport_subset u
  refine periodic_member ho hm (wrap_sol hu) (wrap_mean hu) (planarCurl_contDiff hu.smooth)
    (hu.compact.of_isClosed_subset (isClosed_tsupport _) h) (h.trans hu.inside) ?_
  apply scalar_of_chart ho _ (h.trans hu.inside)
  · intro x hx
    rw [AdjointScalar.curl_apply,TwoDisk.curl_congr ((ho.rep hu).away hx)]
    have hz : planarCurl 0 = 0 := by simpa only [zero_smul] using TwoDisk.curl_smul (0:ℝ) u
    rw [hz]
    rfl
  intro x hx
  exact TwoDisk.curl_congr ((ho.rep hu).near ho.isOpen hx)

theorem periodic_mixed (ho : Flat O) (hm : m ≤ 1)
    (hu : Supported O u) (hv : Supported O v) :
    Member (admissible ho hm E) (TwoDisk.mixed u v) ↔ realize m (ℒ (wrap hu) (wrap hv)) ∈ E :=
  periodic_member ho hm (mixed_divergence _ _) (mixed_mean_zero _ _ (wrap_sol hu) (wrap_sol hv))
    (mixed_smooth hu.smooth hv.smooth)
    (hv.compact.of_isClosed_subset (isClosed_tsupport _) (mixed_support u v))
    ((mixed_support u v).trans hv.inside)
    (chart_mixed ho (ho.rep hu) (ho.rep hv) (wrap_sol hu) (wrap_sol hv) hv.inside)

theorem periodic_interaction (ho : Flat O) (hm : m ≤ 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0) :
    Interaction (admissible ho hm E) := by
  have he := realize_mem_lifted (A := E) hm
  have hz' (v : SmoothField) (hv : realize 1 v ∈ lifted E hm) := hz v ((he v).mp hv)
  have hint := mixed_of_returns (closed_lifted hc hm) (hs.pull hm) hz'
  intro u v hu hv ht h₁ h₂
  apply (periodic_mixed ho hm hu hv).mpr
  apply (he _).mp
  rw [LinearizedVorticityOperator.realize_mixed]
  apply hint _ _ (wrap_sol hu) (wrap_sol hv) _
    ((he _).mpr ((periodic_curl ho hm hu).mp h₁)) ((he _).mpr ((periodic_curl ho hm hv).mp h₂))
  rw [← realize_B,(ho.rep hu).steady ho.isOpen (wrap_sol hu) ht,map_zero]
  exact Submodule.zero_mem _

/-- The counting estimate on any flat chart, in both Sobolev topologies. -/
theorem chart_count (ho : Flat O) (hm : m ≤ 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    [Module.Finite ℝ (Scalar O ⧸ admissible ho hm E)] :
    let S := exceptional O (Convections E)
    S.Finite ∧ S.ncard ≤ 2 * Module.finrank ℝ (Scalar O ⧸ admissible ho hm E) := by
  refine exceptional_bound ho.isOpen (periodic_interaction ho hm hc hs hz) ?_
  intro p ρ hr hD ht
  obtain ⟨hψ,hn,hi,_⟩ := radial hr
  exact (Disk.lemma_5_1_torus ho hm hc (by linarith : 0 < ρ/2)
    (by linarith : ρ/2 < ρ) hD hψ hn hi hψ hn hi
    (fun y hy z hz => (periodic_mixed ho hm _ _).mp (ht y hy z hz))).2

end SingleControl.Counting
