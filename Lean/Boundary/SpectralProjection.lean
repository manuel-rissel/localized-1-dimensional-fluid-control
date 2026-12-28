module

public import Boundary.SpectralVelocity

/-!
# The velocity and vorticity Galerkin projections

The curl of a normalized velocity mode is the corresponding scalar mode
times minus the square root of its eigenvalue. Applying the coordinate
functionals to the strong velocity expansion gives the same relation
for the coefficients of an arbitrary strong velocity. Thus curl commutes
with truncation, independently of multiplicities or ordering of modes.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Spatial.DirichletModes

open Filter Set
open scoped InnerProductSpace Topology

variable {Ω : Set Plane} (m : DirichletModes Ω)

theorem mode_coefficient (ho : IsOpen Ω) (hr : H2Regularity Ω)
    (hc : Function.Bijective (curl Ω)) (i : m.ι) (u : X Ω) :
    (-Real.sqrt (m.l i)) * ⟪(m.velocity i).val,val Ω u⟫_ℝ = ⟪m.e i,curl Ω u⟫_ℝ := by
  let L := (-Real.sqrt (m.l i)) • ((innerSL ℝ (m.velocity i).val).comp (val Ω))
  have ha (j : m.ι) : (-Real.sqrt (m.l j)) * ⟪(m.velocity i).val,
      val Ω (reconstruction hc (m.e j))⟫_ℝ = ⟪m.velocity i,m.velocity j⟫_ℝ := by
    rw [← real_inner_smul_right,← map_smul,← map_smul,m.velocity_curl ho hr hc]
    rfl
  have hd : L (reconstruction hc (m.e i)) = 1 := by
    exact (ha i).trans (by rw [real_inner_self_eq_norm_sq,
      m.velocity_orthonormal.norm_eq_one,one_pow])
  have hz (j : m.ι) (hj : j ≠ i) : L (reconstruction hc (m.e j)) = 0 := by
    have h := (ha j).trans (m.velocity_orthonormal.inner_eq_zero hj.symm)
    have he := (mul_eq_zero.mp h).resolve_left
      (neg_ne_zero.mpr (Real.sqrt_pos_of_pos (m.pos j)).ne')
    exact mul_eq_zero_of_right (-Real.sqrt (m.l i)) he
  have hsum := (m.strong_expansion hc u).map L L.continuous
  simp only [Function.comp_def,map_smul,smul_eq_mul] at hsum
  refine hsum.unique ?_
  have h := hasSum_single (f := fun j => ⟪m.e j,curl Ω u⟫_ℝ * L (reconstruction hc (m.e j))) i
    (fun j hj => by rw [hz j hj,mul_zero])
  rwa [hd,mul_one] at h

/-- Orthogonal projection in scalar L². -/
def scalarProjection (s : Finset m.ι) : Scalar Ω →L[ℝ] Scalar Ω :=
  ∑ i ∈ s, (innerSL ℝ (m.e i)).smulRight (m.e i)

/-- Orthogonal projection in vector L² onto the same finite set of modes. -/
def velocityProjection (s : Finset m.ι) : H Ω →L[ℝ] H Ω :=
  ∑ i ∈ s, (innerSL ℝ (m.velocity i).val).smulRight (m.velocity i).val

theorem scalarProjection_apply (s : Finset m.ι) (ω : Scalar Ω) :
    m.scalarProjection s ω = ∑ i ∈ s, ⟪m.e i,ω⟫_ℝ • m.e i := by
  simp only [scalarProjection,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem velocityProjection_apply (s : Finset m.ι) (u : H Ω) :
    m.velocityProjection s u =
      ∑ i ∈ s, ⟪(m.velocity i).val,u⟫_ℝ • (m.velocity i).val := by
  simp only [velocityProjection,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem scalarProjection_bound (s : Finset m.ι) (ω : Scalar Ω) :
    ‖m.scalarProjection s ω‖ ≤ ‖ω‖ := by
  rw [m.scalarProjection_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,m.e.orthonormal.inner_sum]
  simpa [sq] using m.e.orthonormal.sum_inner_products_le (s := s) ω

/-- The same projection acting in H¹ by reconstructing its curl. -/
def strongProjection (hc : Function.Bijective (curl Ω)) (s : Finset m.ι) : X Ω →L[ℝ] X Ω :=
  (reconstruction hc).toContinuousLinearMap.comp ((m.scalarProjection s).comp (curl Ω))

theorem projection_curl (hc : Function.Bijective (curl Ω)) (s : Finset m.ι) (u : X Ω) :
    curl Ω (m.strongProjection hc s u) = m.scalarProjection s (curl Ω u) :=
  curl_reconstruction hc _

theorem projection_velocity (ho : IsOpen Ω) (hr : H2Regularity Ω)
    (hc : Function.Bijective (curl Ω)) (s : Finset m.ι) (u : X Ω) :
    val Ω (m.strongProjection hc s u) = m.velocityProjection s (val Ω u) := by
  change val Ω (reconstruction hc (m.scalarProjection s (curl Ω u))) = _
  rw [m.scalarProjection_apply,m.velocityProjection_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← m.mode_coefficient ho hr hc,mul_comm,mul_smul,map_smul,map_smul,
    m.velocity_curl ho hr hc]

theorem projection_bound (hc : Function.Bijective (curl Ω)) (s : Finset m.ι) :
    ‖m.strongProjection hc s‖ ≤ ‖(reconstruction hc).toContinuousLinearMap‖ * ‖curl Ω‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [mul_assoc]
  exact ((reconstruction hc).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((m.scalarProjection_bound s (curl Ω u)).trans
      ((curl Ω).le_opNorm u)) (norm_nonneg (reconstruction hc).toContinuousLinearMap))

theorem projection_converges (hc : Function.Bijective (curl Ω)) (u : X Ω) :
    Tendsto (fun s => m.strongProjection hc s u) atTop (𝓝 u) := by
  have ht : Tendsto (fun s => m.scalarProjection s (curl Ω u)) atTop (𝓝 (curl Ω u)) := by
    simp only [m.scalarProjection_apply]
    exact m.scalar_expansion _
  have hv := ((reconstruction hc).continuous.tendsto _).comp ht
  rw [reconstruction_curl] at hv
  exact hv

end LocalizedBoundary.Spatial.DirichletModes
