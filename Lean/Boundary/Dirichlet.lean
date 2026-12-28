module

public import Boundary.CompactInverse
public import Boundary.Rellich

/-!
# The variational Dirichlet problem on a bounded open set

Take the closure of the gradients of smooth tests. The inverse gradient T
is compact from this Hilbert space into scalar L². The vector field
−T*ω is the weak gradient of the Dirichlet solution of Δψ = ω.
This proves existence, uniqueness and compactness without boundary
regularity. Only the later passage to second derivatives uses regularity.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {Ω : Set Plane}

theorem gradTest_ae (Ω : Set Plane) (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q) :
    ⇑(gradTest Ω q h k) =ᵐ[volume.restrict Ω] gradient q :=
  ((continuous_gradient h).memLp_of_hasCompactSupport (p := 2)
    (μ := volume.restrict Ω) (compact_gradient k)).coeFn_toLp

/-- The gradient of the canonical representative of a scalar test. -/
def testGrad (Ω : Set Plane) : TestSpace Ω →ₗ[ℝ] H Ω where
  toFun u := gradTest Ω (representative Ω u)
    (representative_represents u).1 (representative_represents u).2.1
  map_add' u v := by
    apply Lp.ext
    filter_upwards [gradTest_ae Ω _ (representative_represents (u+v)).1
      (representative_represents (u+v)).2.1, Lp.coeFn_add
        (gradTest Ω _ (representative_represents u).1 (representative_represents u).2.1)
        (gradTest Ω _ (representative_represents v).1 (representative_represents v).2.1),
      gradTest_ae Ω _ (representative_represents u).1 (representative_represents u).2.1,
      gradTest_ae Ω _ (representative_represents v).1 (representative_represents v).2.1]
      with x hx he hu hv
    rw [hx, he, Pi.add_apply, hu, hv, map_add]
    have hd := fderiv_add ((representative_represents u).1.differentiable (by simp) x)
      ((representative_represents v).1.differentiable (by simp) x)
    exact congrArg gradMap hd |>.trans (map_add gradMap _ _)
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [gradTest_ae Ω _ (representative_represents (a • v)).1
      (representative_represents (a • v)).2.1, Lp.coeFn_smul a
        (gradTest Ω _ (representative_represents v).1 (representative_represents v).2.1),
      gradTest_ae Ω _ (representative_represents v).1 (representative_represents v).2.1]
      with x hx he hv
    rw [hx, RingHom.id_apply, he, Pi.smul_apply, hv, map_smul]
    have hd := fderiv_const_smul ((representative_represents v).1.differentiable (by simp) x) a
    exact congrArg gradMap hd |>.trans (map_smul gradMap _ _)

/-- Strong H¹₀ approximation by smooth interior functions. -/
def DirichletGraph (ψ : Scalar Ω) (G : H Ω) : Prop :=
  ∃ q : ℕ → TestSpace Ω, Tendsto (fun n => (q n).val) atTop (𝓝 ψ) ∧
    Tendsto (fun n => testGrad Ω (q n)) atTop (𝓝 G)

/-- Dirichlet solution in the energy space with the sign convention Δψ = ω. -/
structure WeakPoisson (ω ψ : Scalar Ω) (G : H Ω) : Prop where
  graph : DirichletGraph ψ G
  equation : ∀ v : TestSpace Ω, ⟪testGrad Ω v, G⟫_ℝ = -⟪v.val, ω⟫_ℝ

theorem WeakPoisson.test {ω ψ : Scalar Ω} {G : H Ω} (h : WeakPoisson ω ψ G)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q)
    (hs : tsupport q ⊆ Ω) :
    ⟪gradTest Ω q hq k, G⟫_ℝ = -(∫ x in Ω, q x * ω x) := by
  have h2 : MemLp q 2 (volume.restrict Ω) := hq.continuous.memLp_of_hasCompactSupport k
  have hr : Represents (h2.toLp q) q := ⟨hq, k, hs, h2.coeFn_toLp.symm⟩
  let v : TestSpace Ω := ⟨h2.toLp q, q, hr⟩
  have he : representative Ω v = q := (representative_represents v).unique hr
  have hv : testGrad Ω v = gradTest Ω q hq k := by
    apply Lp.ext
    have ha := gradTest_ae Ω _ (representative_represents v).1
      (representative_represents v).2.1
    exact ha.trans ((congrArg gradient he).eventuallyEq.trans (gradTest_ae Ω q hq k).symm)
  rw [← hv,h.equation, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [h2.coeFn_toLp] with x hx
  change ⟪(h2.toLp q) x, ω x⟫_ℝ = _
  rw [hx,Real.inner_apply,mul_comm]

theorem compact_test_image (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    TotallyBounded ((TestSpace Ω).subtypeₗᵢ '' {v | ‖testGrad Ω v‖ ≤ 1}) := by
  apply (compact_tests ho hb).subset
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨hs,hk,hu,he⟩ := representative_represents v
  exact ⟨representative Ω v,hs,hk,hu,he,hv⟩

theorem test_poincare (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : TestSpace Ω, ‖v.val‖ ≤ C * ‖testGrad Ω v‖ :=
  bound_from_unit _ _ (compact_test_image ho hb)

theorem DirichletGraph.energy_test {φ ψ ω : Scalar Ω} {G V : H Ω}
    (hv : DirichletGraph φ V) (h : WeakPoisson ω ψ G) :
    ⟪V,G⟫_ℝ = -⟪φ,ω⟫_ℝ := by
  obtain ⟨q,hq,hd⟩ := hv
  exact tendsto_nhds_unique (hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G)))
    ((hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ω))).neg.congr
      (fun n => (h.equation (q n)).symm))

theorem WeakPoisson.unique (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ φ ω : Scalar Ω} {G V : H Ω} (h : WeakPoisson ω ψ G) (h' : WeakPoisson ω φ V) :
    ψ = φ ∧ G = V := by
  have hm : ⟪G-V,G-V⟫_ℝ = 0 := by
    rw [inner_sub_right,inner_sub_left,inner_sub_left,
      h.graph.energy_test h,h'.graph.energy_test h,h.graph.energy_test h',
      h'.graph.energy_test h',sub_self]
  have hg : G = V := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hm)
  refine ⟨?_,hg⟩
  obtain ⟨q,hq,hd⟩ := h.graph
  obtain ⟨p,hp,ht⟩ := h'.graph
  obtain ⟨C,_,hc⟩ := test_poincare ho hb
  have hh := le_of_tendsto_of_tendsto' (hq.sub hp).norm
    ((hd.sub ht).norm.const_mul C) (fun n => by simpa using hc (q n - p n))
  simpa [hg,sub_eq_zero] using hh

/-- The solution operator sending ω to the weak gradient of ψ is compact. -/
theorem weak_poisson_compact (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ B : Scalar Ω →L[ℝ] H Ω, IsCompactOperator B ∧
      ∀ ω, ∃ ψ, WeakPoisson ω ψ (B ω) := by
  let D := testGrad Ω
  let W := D.range.topologicalClosure
  have : IsClosed (W : Set (H Ω)) := D.range.isClosed_topologicalClosure
  have : CompleteSpace W := IsClosed.completeSpace_coe
  obtain ⟨T, ht, hk⟩ := compact_inverse D (TestSpace Ω).subtypeₗᵢ (compact_test_image ho hb)
  let B := W.subtypeL.comp (-adjoint T)
  refine ⟨B, (compact_adjoint T hk).neg.clm_comp W.subtypeL, ?_⟩
  intro ω
  let v : W := -(adjoint T ω)
  refine ⟨T v, ?_, ?_⟩
  · obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (completed_dense D v)
    choose q hq using hw
    have he : (fun n => completed D (q n)) = w := funext hq
    rw [← he] at hw'
    refine ⟨q, ?_, W.subtypeL.continuous.continuousAt.tendsto.comp hw'⟩
    exact (T.continuous.continuousAt.tendsto.comp hw').congr
      (fun n => ht (q n))
  · intro u
    change ⟪completed D u, -(adjoint T ω)⟫_ℝ = _
    rw [inner_neg_right, adjoint_inner_right,ht]
    rfl

end LocalizedBoundary.Spatial
