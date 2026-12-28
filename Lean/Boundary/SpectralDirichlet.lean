module

public import Boundary.SpectralBasis
public import Boundary.Dirichlet

/-!
# The Dirichlet vorticity modes

The operator B taking vorticity to the gradient of the solution of
Δψ = ω is compact. The energy identity identifies B*B with the inverse
of the positive Dirichlet Laplacian. This avoids choosing a second
realization of that Laplacian or assuming any boundary regularity.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Spatial

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

variable {Ω : Set Plane}

theorem WeakPoisson.smul {ω ψ : Scalar Ω} {G : H Ω} (h : WeakPoisson ω ψ G) (c : ℝ) :
    WeakPoisson (c • ω) (c • ψ) (c • G) := by
  obtain ⟨q,hq,hd⟩ := h.graph
  refine ⟨⟨fun n => c • q n, hq.const_smul c, ?_⟩, ?_⟩
  · simpa only [map_smul] using hd.const_smul c
  · intro v
    rw [real_inner_smul_right,real_inner_smul_right,h.equation,mul_neg]

/-- Each normalized eigenfunction belongs to H¹₀ and solves
Δeᵢ = −λᵢ eᵢ against all interior tests. -/
structure DirichletModes (Ω : Set Plane) where
  ι : Type
  countable : Countable ι
  e : HilbertBasis ι ℝ (Scalar Ω)
  l : ι → ℝ
  pos : ∀ i, 0 < l i
  escape : Tendsto l cofinite atTop
  G : ι → H Ω
  weak : ∀ i, WeakPoisson ((-l i) • e i) (e i) (G i)

theorem dirichlet_modes (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Nonempty (DirichletModes Ω) := by
  obtain ⟨B,hB,hw⟩ := weak_poisson_compact ho hb
  let A := (adjoint B).comp B
  have ha (u v : Scalar Ω) : ⟪u,A v⟫_ℝ = ⟪B u,B v⟫_ℝ := adjoint_inner_right B u (B v)
  have hs : A.IsSymmetric := by
    intro x y
    exact (adjoint_inner_left B y (B x)).trans (ha x y).symm
  have hp (x : Scalar Ω) (hx : x ≠ 0) : 0 < ⟪x,A x⟫_ℝ := by
    rw [ha,real_inner_self_pos]
    intro hz
    apply hx
    rw [← Submodule.mem_bot ℝ,← testSpace_orthogonal_eq_bot ho]
    obtain ⟨ψ,hψ⟩ := hw x
    intro v hv
    have he := hψ.equation ⟨v,hv⟩
    rw [hz,inner_zero_right] at he
    exact neg_eq_zero.mp he.symm
  obtain ⟨ι,e,l,hc,he,hdiag⟩ := Spectral.positive_basis (hB.clm_comp (adjoint B)) hs hp
  refine ⟨ι,hc,e,l,fun i => (hdiag i).1,he,fun i => (-l i) • B (e i),?_⟩
  intro i
  obtain ⟨ψ,hψ⟩ := hw (e i)
  have hm : ψ = -(A (e i)) := by
    apply ext_inner_left ℝ
    intro x
    obtain ⟨φ,hφ⟩ := hw x
    rw [inner_neg_right,ha,real_inner_comm (B (e i)), hψ.graph.energy_test hφ,
      neg_neg,real_inner_comm]
  have hi : (-l i) • ψ = e i := by
    rw [hm,(hdiag i).2,neg_smul,smul_neg,neg_neg,smul_inv_smul₀ (hdiag i).1.ne']
  exact hi ▸ hψ.smul (-l i)

namespace DirichletModes

variable (m : DirichletModes Ω)

theorem gradient_pairing {ψ : Scalar Ω} {D : H Ω}
    (h : DirichletGraph ψ D) (i : m.ι) :
    ⟪D,m.G i⟫_ℝ = m.l i * ⟪ψ,m.e i⟫_ℝ := by
  rw [h.energy_test (m.weak i),real_inner_smul_right,neg_mul,neg_neg]

theorem gradient_orthogonal [DecidableEq m.ι] (i j : m.ι) :
    ⟪m.G i,m.G j⟫_ℝ = if i = j then m.l j else 0 := by
  rw [m.gradient_pairing (m.weak i).graph,orthonormal_iff_ite.mp m.e.orthonormal]
  split <;> simp

theorem scalar_expansion (x : Scalar Ω) :
    HasSum (fun i => ⟪m.e i,x⟫_ℝ • m.e i) x := by
  simpa only [m.e.repr_apply_apply] using m.e.hasSum_repr x

end DirichletModes
end LocalizedBoundary.Spatial
