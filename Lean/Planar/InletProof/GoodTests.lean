module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InletProof.VelocityDual
public import FlowAnalysis.Separation

/-! # Density of velocities from smooth vorticities on the good open set -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable (Ω A : Set Plane)

/-- Smooth vorticities supported on the open set of usable labels. -/
def goodTests : Submodule ℝ (TestSpace Ω) where
  carrier := {q | tsupport (representative Ω q) ⊆ A}
  add_mem' := by
    intro q v hq hv
    change tsupport (representative Ω (q+v)) ⊆ A
    rw [map_add]
    exact (tsupport_add _ _).trans (union_subset hq hv)
  zero_mem' := by
    change tsupport (representative Ω 0) ⊆ A
    simp
  smul_mem' := by
    intro c q hq
    change tsupport (representative Ω (c • q)) ⊆ A
    rw [map_smul]
    exact (tsupport_smul_subset_right (fun _ ↦ c) _).trans hq

variable {Ω A}

def velocity (dom : Domain Ω Γ) : TestSpace Ω →L[ℝ] H Ω :=
  (val Ω).comp ((reconstruction dom.curl_bijective).toContinuousLinearMap.comp
    (TestSpace Ω).subtypeL)

theorem vanishes_on_good (dom : Domain Ω Γ) (ha : IsOpen A) (hs : A ⊆ Ω)
    {z : Scalar Ω} (hz : ∀ q ∈ goodTests Ω A, ⟪z,q.val⟫_ℝ = 0) :
    ∀ᵐ p ∂volume.restrict A, z p = 0 := by
  have : IsFiniteMeasure ((volume : Measure Plane).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact dom.bounded.measure_lt_top⟩
  have hi : IntegrableOn (⇑z) A :=
    IntegrableOn.mono_set ((Lp.memLp z).integrable (by norm_num)) hs
  have h0 : ∀ᵐ p : Plane, p ∈ A → z p = 0 := by
    apply ha.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro f hf hc ht
    have hm : MemLp f 2 (volume.restrict Ω) :=
      hf.continuous.memLp_of_hasCompactSupport hc
    have hr : Represents (hm.toLp f) f := ⟨hf,hc,ht.trans hs,hm.coeFn_toLp.symm⟩
    let q : TestSpace Ω := ⟨hm.toLp f,f,hr⟩
    have he : representative Ω q = f := (representative_represents q).unique hr
    have hq : q ∈ goodTests Ω A := by
      change tsupport (representative Ω q) ⊆ A
      rwa [he]
    have h := hz q hq
    rw [L2.inner_def] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (show (∫ p in Ω, f p * z p) = _ from ?_)
    · have he' (p : Plane) (hp : p ∉ A) : f p * z p = 0 :=
        mul_eq_zero_of_left (by_contra fun h => hp (ht (subset_tsupport f h))) _
      simp only [smul_eq_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (fun p hp => he' p (fun h => hp (hs h)))]
    · apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with p hp
      change f p * z p = ⟪z p,hm.toLp f p⟫_ℝ
      rw [Real.inner_apply,hp,mul_comm]
  exact (ae_restrict_iff' ha.measurableSet).mpr h0

/-- Vorticities supported on the good open set recover every smooth
target after curl inversion in the energy norm. -/
theorem good_dense (dom : Domain Ω Γ) (ha : IsOpen A) (hs : A ⊆ Ω)
    (ht : Transverse Ω A) (q : TestSpace Ω) :
    velocity dom q ∈ closure (velocity dom '' (goodTests Ω A : Set (TestSpace Ω))) := by
  let M := (goodTests Ω A).map (velocity dom).toLinearMap
  change velocity dom q ∈ M.topologicalClosure
  refine (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish _
    M.isClosed_topologicalClosure _).mpr ?_
  intro L hL
  obtain ⟨z,G,hg,h⟩ := dual_scalar dom L
  have hv : ∀ v ∈ goodTests Ω A, ⟪z,v.val⟫_ℝ = 0 := by
    intro v hv
    have hx := hL _ (M.le_topologicalClosure (show velocity dom v ∈ M from ⟨v,hv,rfl⟩))
    exact neg_eq_zero.mp ((h v.val).symm.trans hx)
  have he := graph_zero dom hg ha hs ht (vanishes_on_good dom ha hs hv)
  exact (h q.val).trans (by rw [he,inner_zero_left,neg_zero])

end Planar.InletProof
