module

public import Boundary.VelocityBasis

/-!
# Uniform Galerkin approximation in the velocity norm

A velocity coefficient squared, multiplied by its eigenvalue, is the
corresponding vorticity coefficient squared. Bessel's inequality thus
bounds the error from all omitted modes above a fixed threshold. Passing
to the limit in the larger projection uses completeness of the velocity
modes. Only finitely many eigenvalues lie below the threshold.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Spatial Set Filter
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane} (h : Domain Ω Γ) (m : DirichletModes Ω)

include h

/-- The estimate for an arbitrary finite collection of high modes. -/
private theorem Domain.galerkin_high (t : Finset m.ι) {R : ℝ} (hr : 0 < R)
    (ht : ∀ i ∈ t, R ≤ m.l i) (u : X Ω) :
    ‖m.velocityProjection t (val Ω u)‖ ^ 2 ≤ ‖curl Ω u‖ ^ 2 / R := by
  classical
  have hv : Orthonormal ℝ (fun i => (m.velocity i).val) :=
    orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp m.velocity_orthonormal i j)
  let a (i : m.ι) := ⟪(m.velocity i).val,val Ω u⟫_ℝ
  have hc (i : m.ι) : ‖⟪m.e i,curl Ω u⟫_ℝ‖ ^ 2 = m.l i * (a i)^2 := by
    rw [← m.mode_coefficient h.isOpen (h2_of_smooth h.isOpen h.bounded h.smooth)
      h.curl_bijective, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, Real.sq_sqrt (m.pos i).le]
  rw [le_div_iff₀ hr, mul_comm, m.velocityProjection_apply, ← real_inner_self_eq_norm_sq,
    hv.inner_sum a a, Finset.mul_sum]
  refine le_trans ?_ (m.e.orthonormal.sum_inner_products_le (s := t) (curl Ω u))
  apply Finset.sum_le_sum
  intro i hi
  rw [hc]
  simpa [sq] using mul_le_mul_of_nonneg_right (ht i hi) (sq_nonneg (a i))

/-- The threshold controls the entire omitted tail, independently of
how the eigenfunctions were indexed. -/
theorem Domain.galerkin_tail (s : Finset m.ι) {R : ℝ} (hr : 0 < R)
    (hs : ∀ i ∉ s, R ≤ m.l i) (u : X Ω) :
    ‖val Ω u - m.velocityProjection s (val Ω u)‖ ^ 2 ≤ ‖curl Ω u‖ ^ 2 / R := by
  classical
  have ht : Tendsto (fun t => m.velocityProjection t (val Ω u)) atTop (𝓝 (val Ω u)) :=
    h.velocity_converges m ⟨val Ω u, val_mem Ω u⟩
  apply le_of_tendsto ((ht.sub_const (m.velocityProjection s (val Ω u))).norm.pow 2)
  filter_upwards [eventually_ge_atTop s] with t hst
  have he : m.velocityProjection t (val Ω u) - m.velocityProjection s (val Ω u) =
      m.velocityProjection (t \ s) (val Ω u) := by
    rw [m.velocityProjection_apply, m.velocityProjection_apply, m.velocityProjection_apply,
      Finset.sum_sdiff_eq_sub hst]
  rw [he]
  exact h.galerkin_high m _ hr (fun i hi => hs i (Finset.mem_sdiff.mp hi).2) u

/-- One finite set of modes works simultaneously for all velocities.
Every larger finite set satisfies the same error bound. -/
theorem Domain.galerkin_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset m.ι, ∀ t : Finset m.ι, s ⊆ t → ∀ u : X Ω,
      ‖val Ω u - m.velocityProjection t (val Ω u)‖ ≤ ε * ‖curl Ω u‖ := by
  let R := (ε ^ 2)⁻¹
  have hr : 0 < R := by unfold R; positivity
  have hf : {i | ¬ R ≤ m.l i}.Finite :=
    eventually_cofinite.mp (m.escape.eventually (eventually_ge_atTop _))
  refine ⟨hf.toFinset, fun t ht u => ?_⟩
  have hs : ∀ i ∉ t, R ≤ m.l i := by
    intro i hi
    exact of_not_not fun hn => hi (ht (hf.mem_toFinset.mpr hn))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).mp
  rw [mul_pow, mul_comm, ← div_inv_eq_mul]
  exact h.galerkin_tail m t hr hs u

/-- A projection chosen at prescribed accuracy on the unit curl ball. -/
theorem Domain.galerkin_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset m.ι, ∀ u : X Ω,
      ‖val Ω u - m.velocityProjection s (val Ω u)‖ ≤ ε * ‖curl Ω u‖ := by
  obtain ⟨s,hs⟩ := h.galerkin_uniform m ε hε
  exact ⟨s,hs s (Finset.Subset.refl s)⟩

end LocalizedBoundary
