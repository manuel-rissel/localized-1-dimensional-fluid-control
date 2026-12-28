module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinTime
public import Boundary.Interpolation

/-!
# Interpolation for tangent velocity fields by scalar extension

A tangent velocity need not vanish on the wall. Extend each of its
components to the whole plane before applying the scalar Ladyzhenskaya
inequality. The inverse curl map absorbs the full H¹ norm of this extension.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory Set

/-- Componentwise H¹ extension with simultaneous L² and H¹ bounds.
Only existence for each input is needed. -/
structure ComponentExtension (Ω : Set Plane) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  extend (v : X Ω) (i : Fin 2) :
    ∃ (z : Scalar univ) (G : H univ), DirichletGraph z G ∧
      (⇑z =ᵐ[volume.restrict Ω] fun x => val Ω v x i) ∧
      ‖z‖ ≤ C * ‖val Ω v‖ ∧ ‖G‖ ≤ C * ‖v‖

namespace ComponentExtension

variable {Ω Γ : Set Plane} {C : ℝ}

private theorem component_four (e : ComponentExtension Ω C) (v : X Ω) (i : Fin 2) :
    IntegrableOn (fun x => ‖val Ω v x i‖ ^ 4) Ω ∧
      (∫ x in Ω, ‖val Ω v x i‖ ^ 4) ≤ (ladyConstant * (C * ‖val Ω v‖) * (C * ‖v‖))^2 := by
  obtain ⟨z,G,hg,he,hz,hG⟩ := e.extend v i
  have hm := hg.memLp
  have ht : Integrable (fun x => ‖z x‖ ^ 4) (volume.restrict (univ : Set Plane)) :=
    hm.integrable_norm_pow (by norm_num)
  have hμ : volume.restrict Ω ≤ volume.restrict (univ : Set Plane) :=
    Measure.restrict_mono_set _ (subset_univ _)
  have hae : (fun x => ‖z x‖ ^ 4) =ᵐ[volume.restrict Ω] fun x => ‖val Ω v x i‖ ^ 4 := by
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨(ht.mono_measure hμ).congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  refine (integral_mono_measure hμ (ae_of_all _ fun _ => by positivity) ht).trans ?_
  rw [FlowAnalysis.CompactLadyzhenskaya.integral_norm_pow_eq _
    (Lp.aestronglyMeasurable z) 4 (by norm_num)]
  have hc := e.nonneg
  have hl := ladyConstant_nonneg
  refine le_trans hg.lady ?_
  rw [← mul_pow, ← mul_pow]
  gcongr

private theorem vector_four (v : Vec) : ‖v‖ ^ 4 ≤ 2 * (‖v 0‖ ^ 4 + ‖v 1‖ ^ 4) := by
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [← sub_nonneg, show 2 * (‖v 0‖ ^ (2*2) + ‖v 1‖ ^ (2*2)) -
    (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2 = (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)^2 by ring]
  exact sq_nonneg _

set_option maxHeartbeats 1000000 in
/-- The usual extension bounds imply the precise energy-variable
interpolation needed in the time compactness theorem. -/
theorem interpolation (e : ComponentExtension Ω C) (h : Domain Ω Γ) :
    VelocityInterpolation Ω
      (2 * ladyConstant * C^2 * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖) := by
  let R := (reconstruction h.curl_bijective).toContinuousLinearMap
  have hc := e.nonneg
  have hl := ladyConstant_nonneg
  have major (v : X Ω) :
      IntegrableOn (fun x => ‖val Ω v x‖ ^ 4) Ω ∧
      (∫ x in Ω, ‖val Ω v x‖ ^ 4) ≤ 2 * ((∫ x in Ω, ‖val Ω v x 0‖ ^ 4) +
        ∫ x in Ω, ‖val Ω v x 1‖ ^ 4) := by
    obtain ⟨hi,_⟩ := e.component_four v 0
    obtain ⟨hj,_⟩ := e.component_four v 1
    have ht := (Integrable.add hi hj).const_mul 2
    have hu : IntegrableOn (fun x => ‖val Ω v x‖ ^ 4) Ω := by
      refine ht.mono' ((Lp.aestronglyMeasurable (val Ω v)).norm.pow 4) ?_
      filter_upwards with x
      simp only [Real.norm_of_nonneg (show 0 ≤ ‖val Ω v x‖^4 by positivity)]
      exact vector_four _
    refine ⟨hu, ?_⟩
    rw [← integral_add hi hj, ← integral_const_mul]
    exact integral_mono hu ht (fun x => vector_four _)
  refine ⟨by positivity, fun v => (major v).1, ?_⟩
  intro v
  have hv : ‖v‖ ≤ ‖R‖ * ‖curl Ω v‖ := by
    have he : R (curl Ω v) = v := reconstruction_curl h.curl_bijective _
    exact (congrArg norm he).symm.le.trans (R.le_opNorm _)
  refine (major v).2.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (e.component_four v 0).2 (e.component_four v 1).2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  change _ ≤ (2 * ladyConstant * C^2 * ‖R‖ * ‖val Ω v‖ * ‖curl Ω v‖)^2
  rw [show 2 * ladyConstant * C^2 * ‖R‖ * ‖val Ω v‖ * ‖curl Ω v‖ =
    2 * (ladyConstant * (C * ‖val Ω v‖) * (C * (‖R‖ * ‖curl Ω v‖))) by ring]
  rw [← two_mul]
  conv_rhs => rw [mul_pow]
  rw [← mul_assoc, ← sq]
  gcongr

end ComponentExtension
end LocalizedBoundary
