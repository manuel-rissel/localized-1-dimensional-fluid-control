module
public import Boundary.EnergyFlow

/-!
# Recovering the Dirichlet gradient of the limiting vorticity

A Dirichlet gradient determines its scalar primitive continuously, and the
primitive determines the velocity by curl inversion. Weak compactness of
the gradients thus identifies a primitive whose velocity is the given
strong limit. Injectivity of the value map identifies its curl.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory PDE.Analysis.WeakCompactness
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane}

/-- First project onto the closed space of Dirichlet gradients. This makes
both the primitive and its gradient bounded operators on the ambient L². -/
theorem primitive_operator (h : Domain Ω Γ) :
    ∃ (P : H Ω →L[ℝ] Scalar Ω) (Q : H Ω →L[ℝ] H Ω),
      (∀ {z : Scalar Ω} {D : H Ω}, DirichletGraph z D → P D = z) ∧
      ∀ D, DirichletGraph (P D) (Q D) := by
  obtain ⟨T, ht, _⟩ := compact_inverse (testGrad Ω) (TestSpace Ω).subtypeₗᵢ
    (compact_test_image h.isOpen h.bounded)
  have : IsClosed (gradientSpace Ω : Set (H Ω)) :=
    (testGrad Ω).range.isClosed_topologicalClosure
  have : CompleteSpace (gradientSpace Ω) := IsClosed.completeSpace_coe
  let π := (gradientSpace Ω).orthogonalProjectionOnto
  let P := T.comp π
  have hπ (D : gradientSpace Ω) : π D.val = D :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self D
  have he (q : TestSpace Ω) : P (testGrad Ω q) = q.val :=
    (congrArg T (hπ (completed (testGrad Ω) q))).trans (ht q)
  have hp {z : Scalar Ω} {D : H Ω} (hg : DirichletGraph z D) : P D = z := by
    obtain ⟨q, hz, hD⟩ := hg
    exact tendsto_nhds_unique ((P.continuous.tendsto D).comp hD)
      (hz.congr fun n ↦ (he (q n)).symm)
  refine ⟨P, (gradientSpace Ω).subtypeL.comp π, hp, fun D ↦ ?_⟩
  obtain ⟨z, hz⟩ := primitive_of_gradient h.isOpen h.bounded (π D)
  have hid : P D = z := (congrArg T (hπ (π D))).symm.trans (hp hz)
  rw [hid]
  exact hz

/-- A convergent sequence of images with uniformly bounded preimages
has a preimage of its limit by weak compactness of the Hilbert ball. -/
private theorem bounded_image_limit {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : E →L[ℝ] V) (u : ℕ → E) {M : ℝ} (hb : ∀ n, ‖u n‖ ≤ M)
    (v : V) (hv : Tendsto (fun n => A (u n)) atTop (𝓝 v)) :
    ∃ w : E, A w = v := by
  have hbounded : Bornology.IsBounded (range u) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨M, by rintro _ ⟨n,rfl⟩; exact hb n⟩
  obtain ⟨w,U,hU,hw⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter
    atTop _ hbounded
  refine ⟨w, ext_inner_left ℝ fun z ↦ ?_⟩
  have ht : Tendsto (fun n ↦ ⟪z,A (u n)⟫_ℝ) U (𝓝 ⟪z,A w⟫_ℝ) := by
    simpa only [LinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      using tendsto_evaluation hw ((innerSL ℝ z).comp A)
  exact tendsto_nhds_unique ht (((innerSL ℝ z).continuous.tendsto v).comp (hv.mono_left hU))

set_option maxHeartbeats 1200000 in
/-- A uniform L² bound on the vorticity gradients passes the zero-trace
gradient graph to a strong L² limit of the velocities. -/
theorem Domain.gradient_limit (h : Domain Ω Γ) {μ : Measure ℝ}
    (u : ℕ → Lp (X Ω) 2 μ) (v : Lp (X Ω) 2 μ) (G : ℕ → ℝ → H Ω) {B : ℝ}
    (hg : ∀ n, ∀ᵐ t ∂μ, DirichletGraph (curl Ω (u n t)) (G n t))
    (hG : ∀ n, MemLp (G n) 2 μ) (hb : ∀ n, (∫ t, ‖G n t‖^2 ∂μ) ≤ B)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop
      (𝓝 ((val Ω).compLpL 2 μ v))) :
    ∃ D : ℝ → H Ω, MemLp D 2 μ ∧ ∀ᵐ t ∂μ, DirichletGraph (curl Ω (v t)) (D t) := by
  obtain ⟨P, Q, hp, hq⟩ := primitive_operator h
  let R := (reconstruction h.curl_bijective).toContinuousLinearMap
  let A := (val Ω).comp (R.comp P)
  let g := fun n ↦ (hG n).toLp (G n)
  have hbound (n : ℕ) : ‖g n‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rw [Lp.norm_sq_eq_integral_norm_sq]
    refine (integral_congr_ae ?_).trans_le (hb n)
    filter_upwards [(hG n).coeFn_toLp] with t ht
    rw [show g n t = G n t from ht]
  have he (n : ℕ) : A.compLpL 2 μ (g n) = (val Ω).compLpL 2 μ (u n) := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (g n), (val Ω).coeFn_compLpL (u n),
      (hG n).coeFn_toLp, hg n] with t ht hu hgt hgr
    rw [ht, hu, show g n t = G n t from hgt, show A (G n t) = val Ω (R (P (G n t))) from rfl,
      hp hgr]
    exact congrArg (val Ω) (reconstruction_curl h.curl_bijective _)
  obtain ⟨w, hw⟩ := bounded_image_limit (A.compLpL 2 μ) g hbound _
    (hv.congr fun n ↦ (he n).symm)
  refine ⟨fun t => Q (w t), (Lp.memLp w).continuousLinearMap_comp Q, ?_⟩
  filter_upwards [A.coeFn_compLpL w, (val Ω).coeFn_compLpL v] with t ha ht
  rw [hw, ht] at ha
  have hv' : v t = R (P (w t)) := val_injective h.isOpen ha
  rw [hv', show curl Ω (R (P (w t))) = P (w t) from curl_reconstruction h.curl_bijective _]
  exact hq _

end LocalizedBoundary
