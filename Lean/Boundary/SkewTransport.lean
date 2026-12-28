module
public import Boundary.Polarization
public import Boundary.ScalarSkew
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Cancellation of the convection form

Read each component of the velocity as a scalar Sobolev function in
Euclidean coordinates. Its weak gradient is the corresponding column
of the velocity jet. The product rows already constructed in L² give
integrability of every term. Summing the scalar cancellations and
polarizing then gives skew symmetry.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Spatial SobolevSpace
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K : ℝ}

namespace Spatial

/-- Weak gradient of one component, in Euclidean coordinates. -/
def componentGradient (v : X Ω) (i : Fin 2) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun j : Fin 2 => v.val j.succ (vectorEquiv.symm x) i)

theorem componentGradient_mem (ho : IsOpen Ω) (v : X Ω) (i : Fin 2) :
    MemLp (componentGradient v i) 2 (volume.restrict (region Ω)) :=
  MemLp.of_eval_piLp fun j => (velocity_memLp ho (v.val j.succ)).eval_piLp i

theorem componentGradient_weak (ho : IsOpen Ω) (v : X Ω) (i j : Fin 2) :
    HasWeakDerivativeOn (region Ω) [j] (fun x => val Ω v (vectorEquiv.symm x) i)
      (fun x => componentGradient v i x j) := by
  refine ⟨memLp_locallyIntegrableOn_domain ((velocity_memLp ho (val Ω v)).eval_piLp i)
      (by norm_num),
    memLp_locallyIntegrableOn_domain ((componentGradient_mem ho v i).eval_piLp j)
      (by norm_num),?_⟩
  intro φ hφ
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul]
  change (∫ x in region Ω, val Ω v (vectorEquiv.symm x) i * fderiv ℝ φ.toFun x (unit j)) =
    -(∫ x in region Ω, componentGradient v i x j * φ.toFun x)
  rw [component_test ho v j i φ.toFun φ.contDiff φ.hasCompactSupport hφ,← coord_integral ho]
  simp [componentGradient,mul_comm]

end Spatial

namespace VelocityInterpolation

/-- The contribution of the derivative in direction j to transport of
the i-th component. -/
private def term (u v : X Ω) (i j : Fin 2) (x : Vec) : ℝ :=
  (val Ω u (vectorEquiv.symm x) j • val Ω v (vectorEquiv.symm x)) i *
    v.val j.succ (vectorEquiv.symm x) i

variable (l : VelocityInterpolation Ω K)
include l

private theorem term_integrable (ho : IsOpen Ω) (u v : X Ω) (i j : Fin 2) :
    Integrable (term u v i j) (volume.restrict (region Ω)) :=
  (((l.row_mem j u v).comp_measurePreserving (inverse_volume ho)).eval_piLp i).integrable_mul
    ((velocity_memLp ho (v.val j.succ)).eval_piLp i)

private theorem row_components (ho : IsOpen Ω) (u v : X Ω) (j : Fin 2) :
    ⟪v.val j.succ,l.row j u v⟫_ℝ =
      ∑ i, ∫ x in region Ω, term u v i j x := by
  rw [L2.inner_def,← integral_finsetSum _ (fun i _ => l.term_integrable ho u v i j),
    ← coord_integral ho]
  apply integral_congr_ae
  filter_upwards [l.row_ae j u v] with x hx
  simp only [hx,PiLp.inner_apply,term,vectorEquiv.symm_apply_apply,Real.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit l in
private theorem along_component (u v : X Ω) (i : Fin 2) (x : Vec) :
    val Ω v (vectorEquiv.symm x) i *
      ⟪val Ω u (vectorEquiv.symm x),componentGradient v i x⟫_ℝ =
      ∑ j, term u v i j x := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [term,componentGradient,Real.inner_apply,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_toLp]
  ring

private theorem component_cancel (h : Domain Ω Γ) (u v : X Ω) (i : Fin 2) :
    (∑ j, ∫ x in region Ω, term u v i j x) = 0 := by
  have hi := l.term_integrable h.isOpen u v i
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  simp only [← along_component]
  refine h.scalar_skew u _ _ ((velocity_memLp h.isOpen (val Ω v)).eval_piLp i)
    (componentGradient_mem h.isOpen v i) (componentGradient_weak h.isOpen v i) ?_
  simp only [along_component]
  exact integrable_finsetSum _ (fun j _ => hi j)

/-- The transport term in the kinetic energy identity vanishes. -/
theorem convection_diagonal (h : Domain Ω Γ) (u v : X Ω) :
    convectionForm l u v v = 0 := by
  unfold convectionForm
  simp only [l.row_components h.isOpen]
  rw [Finset.sum_comm]
  simp only [fun i => l.component_cancel h u v i,Finset.sum_const_zero,neg_zero]

end VelocityInterpolation

/-- Integration by parts in the two transported fields. -/
theorem Domain.skew_transport (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) : SkewTransport l :=
  skew_of_diagonal l (fun u v => l.convection_diagonal h u v)

end LocalizedBoundary
