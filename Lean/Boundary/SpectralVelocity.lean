module

public import Boundary.SpectralGradient

/-!
# Rotated modes for the velocity equation

The normalized rotated gradients are orthonormal on every bounded open
set. The weak potential property for curl-free L² fields gives completeness
among all tangent solenoidal velocities. Strong velocity expansions use
only the existing inverse curl and H² regularity hypotheses.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

variable {Ω : Set Plane}

/-- The weak potential property used to discard harmonic velocities. -/
def WeakPotential (Ω : Set Plane) : Prop :=
  ∀ u : H Ω, (∀ q : TestSpace Ω, ⟪u,turnField Ω (testGrad Ω q)⟫_ℝ = 0) → GradientLimit Ω u

theorem turnField_inner (u v : H Ω) : ⟪turnField Ω u,turnField Ω v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [turnField_ae u,turnField_ae v] with x hx hy
  rw [hx,hy]
  simp [PiLp.inner_apply, Fin.sum_univ_two,add_comm]

namespace DirichletModes
variable (m : DirichletModes Ω)

def velocity (i : m.ι) : Solenoidal Ω :=
  ⟨turnField Ω (m.grad i).val,by
    rw [grad,map_smul]
    exact (Solenoidal Ω).smul_mem _ (m.weak i).graph.zeroTrace.tangent⟩

theorem velocity_orthonormal : Orthonormal ℝ m.velocity := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  exact (turnField_inner (m.grad i).val (m.grad j).val).trans
    (orthonormal_iff_ite.mp m.grad_orthonormal i j)

theorem velocity_complete (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : WeakPotential Ω) : (Submodule.span ℝ (range m.velocity))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  apply (Submodule.mem_bot ℝ).mpr
  apply Subtype.ext
  apply GradientLimit.eq_zero _ u.property
  apply hp
  intro q
  let D : gradientSpace Ω := completed (testGrad Ω) q
  let L := (innerSL ℝ u.val).comp ((turnField Ω).comp (gradientSpace Ω).subtypeL)
  have hz (i : m.ι) : L (m.grad i) = 0 := by
    change ⟪u,m.velocity i⟫_ℝ = 0
    rw [real_inner_comm]
    exact hu _ (Submodule.subset_span (mem_range_self i))
  have h := ((m.gradBasis ho hb).hasSum_repr D).map L L.continuous
  simp only [Function.comp_def,map_smul,m.gradBasis_eq,hz,smul_zero] at h
  exact h.unique hasSum_zero

def velocityBasis (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hp : WeakPotential Ω) :
    HilbertBasis m.ι ℝ (Solenoidal Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot m.velocity_orthonormal (m.velocity_complete ho hb hp)

theorem velocityBasis_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hp : WeakPotential Ω) :
    ⇑(m.velocityBasis ho hb hp) = m.velocity :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The vorticity-normalized velocities have the same coefficients as
the scalar modes. Their series converges in the full velocity H¹ norm. -/
theorem strong_expansion (hc : Function.Bijective (curl Ω)) (u : X Ω) :
    HasSum (fun i => ⟪m.e i,curl Ω u⟫_ℝ • reconstruction hc (m.e i)) u := by
  have h := (m.scalar_expansion (curl Ω u)).map (reconstruction hc) (reconstruction hc).continuous
  simp only [Function.comp_def,map_smul,reconstruction_curl] at h
  exact h

theorem velocity_curl (ho : IsOpen Ω) (hr : H2Regularity Ω)
    (hc : Function.Bijective (curl Ω)) (i : m.ι) :
    val Ω (reconstruction hc ((-Real.sqrt (m.l i)) • m.e i)) = (m.velocity i).val := by
  let c := (Real.sqrt (m.l i))⁻¹
  have h := (m.weak i).smul c
  have hmul : c * (-m.l i) = -Real.sqrt (m.l i) := by
    rw [mul_neg,show c = _ from (rfl : c = (Real.sqrt (m.l i))⁻¹),inv_mul_eq_div]
    congr 1
    apply (div_eq_iff (Real.sqrt_pos_of_pos (m.pos i)).ne').mpr
    rw [← sq,Real.sq_sqrt (m.pos i).le]
  rw [smul_smul,hmul] at h
  obtain ⟨V,hV⟩ := hr _ _ _ h
  have hΔ := laplacian_ae ho V ((-Real.sqrt (m.l i)) • m.e i) (by rw [hV]; exact h.test)
  let z : X Ω := ⟨turnJet V.val,turnJet_mem V.property,
    show turnField Ω (V.val 0) ∈ Solenoidal Ω from hV.symm ▸ h.graph.zeroTrace.tangent⟩
  have hz : curl Ω z = (-Real.sqrt (m.l i)) • m.e i := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω z.val,turnField_ae (V.val 1),
      turnField_ae (V.val 2),hΔ] with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (V.val 1) x 1 - turnField Ω (V.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  rw [← hz,reconstruction_curl]
  exact congrArg (turnField Ω) hV

end DirichletModes
end LocalizedBoundary.Spatial
