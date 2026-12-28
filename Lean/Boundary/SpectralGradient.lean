module

public import Boundary.SpectralDirichlet
public import Boundary.Regularity

/-!
# Completeness in the Dirichlet energy norm

Normalize each eigenfunction gradient by the square root of the
eigenvalue. An energy vector orthogonal to these normalized gradients
has a primitive orthogonal to every scalar mode. Its primitive vanishes,
so the vector vanishes as well. The resulting Parseval identity controls
the differentiated Galerkin sums.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Spatial
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

variable {Ω : Set Plane}

def gradientSpace (Ω : Set Plane) : Submodule ℝ (H Ω) :=
  (testGrad Ω).range.topologicalClosure

theorem DirichletGraph.mem_gradientSpace {ψ : Scalar Ω} {D : H Ω} (h : DirichletGraph ψ D) :
    D ∈ gradientSpace Ω := by
  obtain ⟨q,_,hd⟩ := h
  exact mem_closure_of_tendsto hd (Eventually.of_forall (fun n => ⟨q n,rfl⟩))

theorem primitive_of_gradient (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (D : gradientSpace Ω) : ∃ ψ, DirichletGraph ψ D.val := by
  obtain ⟨T,ht,_⟩ := compact_inverse (testGrad Ω) (TestSpace Ω).subtypeₗᵢ
    (compact_test_image ho hb)
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (completed_dense (testGrad Ω) D)
  choose q hq using hw
  rw [← (funext hq : (fun n => completed (testGrad Ω) (q n)) = w)] at hw'
  exact ⟨T D,q,(T.continuous.continuousAt.tendsto.comp hw').congr (fun n => ht (q n)),
    (gradientSpace Ω).subtypeL.continuous.continuousAt.tendsto.comp hw'⟩

theorem DirichletGraph.zero_gradient {D : H Ω} (h : DirichletGraph 0 D) : D = 0 := by
  have hz (v : TestSpace Ω) : ⟪testGrad Ω v,D⟫_ℝ = 0 := by
    obtain ⟨hs,hk,_⟩ := representative_represents v
    have he := h.zeroTrace (gradient (representative Ω v)) (smooth_gradient hs) (compact_gradient hk)
    unfold testGrad
    change ⟪ofTest Ω _ (continuous_gradient hs) (compact_gradient hk),D⟫_ℝ = 0
    rw [inner_ofTest,he]
    apply neg_eq_zero.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  obtain ⟨q,_,hd⟩ := h
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact tendsto_nhds_unique (hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := D)))
    (tendsto_const_nhds.congr (fun n => (hz (q n)).symm))

namespace DirichletModes

variable (m : DirichletModes Ω)

def grad (i : m.ι) : gradientSpace Ω :=
  ⟨(Real.sqrt (m.l i))⁻¹ • m.G i,
    (gradientSpace Ω).smul_mem _ (m.weak i).graph.mem_gradientSpace⟩

theorem grad_orthonormal : Orthonormal ℝ m.grad := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪(Real.sqrt (m.l i))⁻¹ • m.G i,(Real.sqrt (m.l j))⁻¹ • m.G j⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,m.gradient_orthogonal]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,← mul_assoc,← mul_inv,← sq,Real.sq_sqrt (m.pos i).le,
      inv_mul_cancel₀ (m.pos i).ne']
  · simp [h]

theorem grad_complete (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    (Submodule.span ℝ (range m.grad))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro D hd
  obtain ⟨ψ,hψ⟩ := primitive_of_gradient ho hb D
  have hz (i : m.ι) : ⟪ψ,m.e i⟫_ℝ = 0 := by
    have h := hd (m.grad i) (Submodule.subset_span (mem_range_self i))
    change ⟪(Real.sqrt (m.l i))⁻¹ • m.G i,D.val⟫_ℝ = 0 at h
    rw [real_inner_smul_left,real_inner_comm,m.gradient_pairing hψ] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (inv_ne_zero (Real.sqrt_pos_of_pos (m.pos i)).ne'))).resolve_left (m.pos i).ne'
  have he : ψ = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    apply (m.e.hasSum_inner_mul_inner ψ ψ).unique
    simp only [hz,zero_mul]
    exact hasSum_zero
  rw [he] at hψ
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext hψ.zero_gradient)

def gradBasis (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    HilbertBasis m.ι ℝ (gradientSpace Ω) := by
  have : IsClosed (gradientSpace Ω : Set (H Ω)) :=
    (testGrad Ω).range.isClosed_topologicalClosure
  have : CompleteSpace (gradientSpace Ω) := IsClosed.completeSpace_coe
  exact HilbertBasis.mkOfOrthogonalEqBot m.grad_orthonormal (m.grad_complete ho hb)

theorem gradBasis_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ⇑(m.gradBasis ho hb) = m.grad := by
  have : IsClosed (gradientSpace Ω : Set (H Ω)) :=
    (testGrad Ω).range.isClosed_topologicalClosure
  have : CompleteSpace (gradientSpace Ω) := IsClosed.completeSpace_coe
  unfold gradBasis
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem grad_coefficient {ψ : Scalar Ω} {D : gradientSpace Ω}
    (h : DirichletGraph ψ D.val) (i : m.ι) :
    ⟪D,m.grad i⟫_ℝ = Real.sqrt (m.l i) * ⟪ψ,m.e i⟫_ℝ := by
  change ⟪D.val,(Real.sqrt (m.l i))⁻¹ • m.G i⟫_ℝ = _
  rw [real_inner_smul_right,m.gradient_pairing h,← mul_assoc]
  have hmul : (Real.sqrt (m.l i))⁻¹ * m.l i = Real.sqrt (m.l i) := by
    rw [inv_mul_eq_div]
    apply (div_eq_iff (Real.sqrt_pos_of_pos (m.pos i)).ne').mpr
    rw [← sq,Real.sq_sqrt (m.pos i).le]
  rw [hmul]

theorem gradient_parseval (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : Scalar Ω} {D : H Ω} (h : DirichletGraph ψ D) :
    HasSum (fun i => m.l i * ⟪ψ,m.e i⟫_ℝ ^ 2) (‖D‖ ^ 2) := by
  let u : gradientSpace Ω := ⟨D,h.mem_gradientSpace⟩
  have hv := (m.gradBasis ho hb).hasSum_inner_mul_inner u u
  rw [m.gradBasis_eq,real_inner_self_eq_norm_sq] at hv
  have hc (i : m.ι) : ⟪u,m.grad i⟫_ℝ * ⟪m.grad i,u⟫_ℝ =
      m.l i * ⟪ψ,m.e i⟫_ℝ ^ 2 := by
    rw [real_inner_comm u,← sq,m.grad_coefficient (D := u) h,mul_pow,Real.sq_sqrt (m.pos i).le]
  simp only [hc] at hv
  exact hv

theorem gradient_expansion (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : Scalar Ω} {D : H Ω} (h : DirichletGraph ψ D) :
    HasSum (fun i => ⟪ψ,m.e i⟫_ℝ • m.G i) D := by
  let u : gradientSpace Ω := ⟨D,h.mem_gradientSpace⟩
  have hv := (m.gradBasis ho hb).hasSum_repr u
  simp only [HilbertBasis.repr_apply_apply,m.gradBasis_eq] at hv
  have hc (i : m.ι) : (gradientSpace Ω).subtypeL (⟪m.grad i,u⟫_ℝ • m.grad i) =
      ⟪ψ,m.e i⟫_ℝ • m.G i := by
    rw [map_smul,real_inner_comm u,m.grad_coefficient (D := u) h]
    change (_ * _) • ((Real.sqrt (m.l i))⁻¹ • m.G i) = _
    rw [smul_smul,mul_comm (Real.sqrt _),mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos_of_pos (m.pos i)).ne',mul_one]
  have hv' := hv.map (gradientSpace Ω).subtypeL (gradientSpace Ω).subtypeL.continuous
  simp only [Function.comp_def,hc] at hv'
  exact hv'

end DirichletModes
end LocalizedBoundary.Spatial
