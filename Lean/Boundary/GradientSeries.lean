module

public import Boundary.EnergyFlow
public import Boundary.GalerkinBalance
public import Boundary.BalanceContraction

/-!
# Dirichlet gradients and spectral truncation

The projection on normalized gradients acts on the entire vector L²
space. On a Dirichlet gradient its coefficients are the scalar Fourier
coefficients multiplied by the square roots of the eigenvalues. Conversely,
a uniform bound on the weighted sums produces a Dirichlet gradient by
closedness of the graph. No additional regularity of the scalar is needed.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Spatial
open Set Filter
open scoped Topology InnerProductSpace

variable {Ω : Set Plane} {z : Scalar Ω} {G : H Ω}

/-- The graph defined by approximation with compactly supported tests
is closed for simultaneous strong convergence of values and gradients. -/
theorem DirichletGraph.isClosed (Ω : Set Plane) :
    IsClosed {p : Scalar Ω × H Ω | DirichletGraph p.1 p.2} := by
  let f (u : TestSpace Ω) := (u.val,testGrad Ω u)
  suffices {p : Scalar Ω × H Ω | DirichletGraph p.1 p.2} = closure (range f) by
    rw [this]
    exact isClosed_closure
  ext p
  constructor
  · rintro ⟨q,hq,hg⟩
    exact mem_closure_of_tendsto (hq.prodMk_nhds hg)
      (Eventually.of_forall fun n => ⟨q n,rfl⟩)
  · intro hp
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hp
    choose q hq using hu
    have h : Tendsto (fun n => f (q n)) atTop (𝓝 p) := ht.congr (fun n => (hq n).symm)
    exact ⟨q,(continuous_fst.tendsto p).comp h,(continuous_snd.tendsto p).comp h⟩

namespace DirichletModes
variable (m : DirichletModes Ω)

theorem ambient_grad_orthonormal : Orthonormal ℝ (fun i => (m.grad i).val) :=
  m.grad_orthonormal.comp_linearIsometry (gradientSpace Ω).subtypeₗᵢ

/-- Orthogonal projection onto the normalized gradients of the retained modes. -/
def gradientProjection (s : Finset m.ι) : H Ω →L[ℝ] H Ω :=
  ∑ i ∈ s, (innerSL ℝ (m.grad i).val).smulRight (m.grad i).val

theorem gradientProjection_formula (s : Finset m.ι) (U : H Ω) :
    m.gradientProjection s U = ∑ i ∈ s, ⟪(m.grad i).val,U⟫_ℝ • (m.grad i).val := by
  simp only [gradientProjection,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem gradientProjection_le (s : Finset m.ι) (U : H Ω) : ‖m.gradientProjection s U‖ ≤ ‖U‖ := by
  rw [m.gradientProjection_formula]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,m.ambient_grad_orthonormal.inner_sum]
  simpa [sq] using m.ambient_grad_orthonormal.sum_inner_products_le (s := s) U

theorem scaled_grad (i : m.ι) (c : ℝ) :
    (√(m.l i) * c) • (m.grad i).val = c • m.G i := by
  change _ • ((√(m.l i))⁻¹ • m.G i) = _
  rw [smul_smul,mul_comm (√(m.l i)),mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos_of_pos (m.pos i)).ne',mul_one]

theorem gradientProjection_apply (hg : DirichletGraph z G) (s : Finset m.ι) :
    m.gradientProjection s G = ∑ i ∈ s, ⟪m.e i,z⟫_ℝ • m.G i := by
  rw [m.gradientProjection_formula]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : ⟪(m.grad i).val,G⟫_ℝ = √(m.l i) * ⟪m.e i,z⟫_ℝ := by
    rw [real_inner_comm,real_inner_comm z]
    exact m.grad_coefficient (D := ⟨G,hg.mem_gradientSpace⟩) hg i
  rw [he,m.scaled_grad]

theorem gradient_sum_le (hg : DirichletGraph z G) (s : Finset m.ι) :
    ‖∑ i ∈ s, ⟪m.e i,z⟫_ℝ • m.G i‖ ≤ ‖G‖ := by
  rw [← m.gradientProjection_apply hg s]
  exact m.gradientProjection_le s G

theorem gradient_sum_sq (c : m.ι → ℝ) (s : Finset m.ι) :
    ‖∑ i ∈ s, c i • m.G i‖^2 = ∑ i ∈ s, m.l i * (c i)^2 := by
  have he (i : m.ι) : (√(m.l i) * c i)^2 = m.l i * (c i)^2 := by
    rw [mul_pow,Real.sq_sqrt (m.pos i).le]
  simp_rw [← m.scaled_grad]
  rw [← real_inner_self_eq_norm_sq,m.ambient_grad_orthonormal.inner_sum
    (fun i => √(m.l i) * c i) (fun i => √(m.l i) * c i)]
  simp only [starRingEnd_apply,star_trivial,← sq,he]

/-- Passing to the strong limit in the finite graph identities. -/
theorem graph_of_gradient_series
    (hs : HasSum (fun i => ⟪m.e i,z⟫_ℝ • m.G i) G) : DirichletGraph z G := by
  have hz : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,z⟫_ℝ • m.e i) atTop (𝓝 z) :=
    m.scalar_expansion z
  have hG : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,z⟫_ℝ • m.G i) atTop (𝓝 G) := hs
  exact (DirichletGraph.isClosed Ω).mem_of_tendsto (hz.prodMk_nhds hG)
    (Eventually.of_forall (fun s => Galerkin.graph m s (fun i _ => ⟪m.e i,z⟫_ℝ) 0))

/-- Bounded spectral Dirichlet energies imply membership in the graph. -/
theorem graph_of_weighted_bound {B : ℝ}
    (hb : ∀ s : Finset m.ι, (∑ i ∈ s, m.l i * (⟪m.e i,z⟫_ℝ)^2) ≤ B) :
    ∃ G : H Ω, DirichletGraph z G ∧ ‖G‖^2 ≤ B ∧
      HasSum (fun i => ⟪m.e i,z⟫_ℝ • m.G i) G := by
  let c (i : m.ι) := √(m.l i) * ⟪m.e i,z⟫_ℝ
  have he (i : m.ι) : ‖c i‖^2 = m.l i * (⟪m.e i,z⟫_ℝ)^2 := by
    unfold c
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (m.pos i).le]
  have hs : Summable (fun i => ‖c i‖^2) := by
    apply summable_of_sum_le (c := B) (fun _ => sq_nonneg _)
    simpa only [he] using hb
  have hu : Summable (fun i => ⟪m.e i,z⟫_ℝ • m.G i) := by
    have ht : Summable (fun i => c i • (m.grad i).val) :=
      (m.ambient_grad_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable c).mpr hs
    simpa only [c,m.scaled_grad] using ht
  let U := ∑' i, ⟪m.e i,z⟫_ℝ • m.G i
  refine ⟨U,m.graph_of_gradient_series hu.hasSum,?_,hu.hasSum⟩
  have ht : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,z⟫_ℝ • m.G i) atTop (𝓝 U) :=
    hu.hasSum
  apply le_of_tendsto (ht.norm.pow 2)
  filter_upwards with s
  rw [m.gradient_sum_sq]
  exact hb s

theorem gradient_series (hg : DirichletGraph z G) :
    HasSum (fun i => ⟪m.e i,z⟫_ℝ • m.G i) G := by
  have hb (s : Finset m.ι) : (∑ i ∈ s, m.l i * (⟪m.e i,z⟫_ℝ)^2) ≤ ‖G‖^2 := by
    rw [← m.gradient_sum_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (m.gradient_sum_le hg s) 2
  obtain ⟨U,hu,_,hs⟩ := m.graph_of_weighted_bound hb
  have hz := hu.sub hg
  rw [sub_self] at hz
  rwa [← sub_eq_zero.mp hz.zero_gradient]

theorem gradientProjection_tendsto (hg : DirichletGraph z G) :
    Tendsto (fun s => m.gradientProjection s G) atTop (𝓝 G) := by
  simp only [m.gradientProjection_apply hg]
  exact m.gradient_series hg

end DirichletModes
end LocalizedBoundary.Spatial
