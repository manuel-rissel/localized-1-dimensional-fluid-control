module

public import Planar.InteriorProof.ResidualPower

/-! # Smooth test data and the two linear maps in the comparison -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable (dom : Domain Ω Γ)

include dom in
theorem scalar_ext {u v : Scalar Ω}
    (h : ∀ q : TestSpace Ω, ⟪q.val,u⟫_ℝ = ⟪q.val,v⟫_ℝ) : u = v := by
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := ℝ), ← testSpace_orthogonal_eq_bot dom.isOpen]
  intro q hq
  rw [inner_sub_right, h ⟨q,hq⟩, sub_self]

include dom in
theorem lap_add (q r : TestSpace Ω) : lap (q+r) = lap q + lap r := by
  apply scalar_ext dom
  intro p
  apply neg_injective
  rw [inner_add_right, neg_add, ← lap_pairing _ (Seed.graph p),
    ← lap_pairing _ (Seed.graph p), ← lap_pairing _ (Seed.graph p), map_add, inner_add_right]

include dom in
theorem lap_smul (a : ℝ) (q : TestSpace Ω) : lap (a • q) = a • lap q := by
  apply scalar_ext dom
  intro p
  apply neg_injective
  rw [real_inner_smul_right, ← mul_neg, ← lap_pairing _ (Seed.graph p),
    ← lap_pairing _ (Seed.graph p), map_smul, real_inner_smul_right]

theorem coupling_add (q r : TestSpace Ω) :
    coupling dom (q+r) = coupling dom q + coupling dom r := by
  apply ContinuousLinearMap.ext
  intro z
  apply scalar_ext dom
  intro p
  have h (v : TestSpace Ω) :
      ⟪p.val,coupling dom v z⟫_ℝ =
        ⟪testGrad Ω v,advect (reconstruction dom.curl_bijective z) p.val⟫_ℝ := by
    rw [test_advection dom _ _ (Seed.graph p), curl_reconstruction]
  rw [add_apply, inner_add_right, h, h, h, map_add, inner_add_left]

theorem coupling_smul (a : ℝ) (q : TestSpace Ω) :
    coupling dom (a • q) = a • coupling dom q := by
  apply ContinuousLinearMap.ext
  intro z
  apply scalar_ext dom
  intro p
  have h (v : TestSpace Ω) :
      ⟪p.val,coupling dom v z⟫_ℝ =
        ⟪testGrad Ω v,advect (reconstruction dom.curl_bijective z) p.val⟫_ℝ := by
    rw [test_advection dom _ _ (Seed.graph p), curl_reconstruction]
  rw [smul_apply, real_inner_smul_right, h, h,
    map_smul, real_inner_smul_left]

/-- Four quantities needed for a reference curve. The product topology
keeps track of exactly the norms entering the comparison. -/
abbrev Data (Ω : Set Plane) :=
  Scalar Ω × H Ω × (Scalar Ω →L[ℝ] Scalar Ω) × Scalar Ω

def pack : TestSpace Ω →ₗ[ℝ] Data Ω where
  toFun q := (q.val, testGrad Ω q, coupling dom q, lap q)
  map_add' q r := by
    rw [map_add, coupling_add, lap_add dom]
    rfl
  map_smul' c q := by
    rw [map_smul, coupling_smul, lap_smul dom]
    rfl

def valid : Submodule ℝ (Data Ω) := (pack dom).range

theorem pack_valid (q : TestSpace Ω) : pack dom q ∈ valid dom := ⟨q,rfl⟩

theorem valid_graph {Q : Data Ω} (h : Q ∈ valid dom) :
    DirichletGraph Q.1 Q.2.1 := by
  obtain ⟨q,rfl⟩ := h
  exact Seed.graph q

def drift (ν : ℝ) (Q : Data Ω) : Scalar Ω := ν • Q.2.2.2 - Q.2.2.1 Q.1

def linearized (Y Z : Data Ω) : Scalar Ω :=
  Y.2.2.1 Z.1 + Z.2.2.1 Y.1

theorem drift_continuous (ν : ℝ) : Continuous (drift (Ω := Ω) ν) := by
  unfold drift
  fun_prop

theorem data_power {ν h : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (Q : Data Ω) (hv : Q ∈ valid dom) (r : Scalar Ω)
    (u : X Ω) (G F : H Ω) (hu : DirichletGraph (curl Ω u) G) :
    2 * ⟪G-Q.2.1, curlFlux ν u G F -
        turnField Ω (val Ω (reconstruction dom.curl_bijective r))⟫_ℝ ≤
      ((2 * ‖h • Q.2.2.1‖ + 1) / h) * ‖curl Ω u-Q.1‖^2 +
      (‖h • (drift ν Q - r)‖^2 / h + (1/ν) * ‖F‖^2) := by
  obtain ⟨q,rfl⟩ := hv
  exact power dom hν hh q r u G F hu

end Planar.Interior.Passage
