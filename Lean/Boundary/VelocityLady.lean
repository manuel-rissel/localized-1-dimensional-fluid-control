module
public import Boundary.SkewTransport
public import Boundary.AtlasLady

/-!
# Velocity interpolation on a bounded smooth domain

Apply the scalar inequality on the domain to each component of the
velocity, retaining the full gradient of that component. The squared
component gradient is bounded by the sum of the squared jet derivatives.
The bounded inverse of curl absorbs the H¹ factor in the result.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial MeasureTheory Set

variable {Ω Γ : Set Plane}

namespace Spatial

theorem component_L2_le (ho : IsOpen Ω) (w : H Ω) (i : Fin 2) :
    (eLpNorm (fun x => w (vectorEquiv.symm x) i) 2 (volume.restrict (region Ω))).toReal ≤
      ‖w‖ := by
  rw [Lp.norm_def, ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable w)
    (inverse_volume ho)]
  exact ENNReal.toReal_mono (velocity_memLp ho w).eLpNorm_lt_top.ne
    (eLpNorm_mono ((velocity_memLp ho w).eval_piLp i).aestronglyMeasurable
      (fun _ => PiLp.norm_apply_le _ _))

private theorem gradient_sq_le (v : X Ω) (i : Fin 2) (x : Plane) :
    ‖componentGradient v i (vectorEquiv x)‖^2 ≤ ‖v.val 1 x‖^2 + ‖v.val 2 x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [componentGradient,WithLp.ofLp_toLp,vectorEquiv.symm_apply_apply]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (v.val 1 x) i) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (v.val 2 x) i) 2)

theorem componentGradient_L2_le (ho : IsOpen Ω) (v : X Ω) (i : Fin 2) :
    (eLpNorm (componentGradient v i) 2 (volume.restrict (region Ω))).toReal ≤ ‖v‖ := by
  let G := componentGradient v i
  have hm := componentGradient_mem ho v i
  have hsq : (eLpNorm G 2 (volume.restrict (region Ω))).toReal^2 =
      ∫ x in region Ω, ‖G x‖^2 := by
    rw [← Lp.norm_toLp G hm, Lp.norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (hm.coeFn_toLp.mono (fun _ h => congrArg (fun w : Vec => ‖w‖^2) h))
  have hi : Integrable (fun x => ‖G x‖^2) (volume.restrict (region Ω)) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hi' := ((coord_volume ho).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hj (w : H Ω) : Integrable (fun x => ‖w x‖^2) (volume.restrict Ω) :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (norm_nonneg v)).mp
  rw [hsq,← coord_integral ho]
  have hle := integral_mono hi' ((hj (v.val 1)).add (hj (v.val 2)))
    (fun x => gradient_sq_le v i x)
  apply hle.trans
  simp only [Pi.add_apply]
  rw [integral_add (hj (v.val 1)) (hj (v.val 2)),← Lp.norm_sq_eq_integral_norm_sq,
    ← Lp.norm_sq_eq_integral_norm_sq]
  change _ ≤ ‖v.val‖^2
  rw [norm_jet_sq]
  exact add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl

end Spatial

namespace VelocityInterpolation

private theorem vector_four (v : Vec) : ‖v‖ ^ 4 ≤ 2 * (‖v 0‖ ^ 4 + ‖v 1‖ ^ 4) := by
  rw [show (4 : ℕ) = 2*2 by rfl,pow_mul,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [← sub_nonneg,show 2 * (‖v 0‖ ^ (2*2) + ‖v 1‖ ^ (2*2)) -
    (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2 = (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)^2 by ring]
  exact sq_nonneg _

theorem of_component_four (h : Domain Ω Γ) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ (v : X Ω) (i : Fin 2), IntegrableOn (fun x => ‖val Ω v x i‖ ^ 4) Ω ∧
      (∫ x in Ω, ‖val Ω v x i‖ ^ 4) ≤ (C * ‖val Ω v‖ * ‖v‖)^2) :
    VelocityInterpolation Ω
      (2 * C * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖) := by
  let R := (reconstruction h.curl_bijective).toContinuousLinearMap
  have major (v : X Ω) :
      IntegrableOn (fun x => ‖val Ω v x‖ ^ 4) Ω ∧
      (∫ x in Ω, ‖val Ω v x‖ ^ 4) ≤ 2 * ((∫ x in Ω, ‖val Ω v x 0‖ ^ 4) +
        ∫ x in Ω, ‖val Ω v x 1‖ ^ 4) := by
    obtain ⟨hi,_⟩ := he v 0
    obtain ⟨hj,_⟩ := he v 1
    have ht := (Integrable.add hi hj).const_mul 2
    have hu : IntegrableOn (fun x => ‖val Ω v x‖ ^ 4) Ω := by
      refine ht.mono' ((Lp.aestronglyMeasurable (val Ω v)).norm.pow 4) ?_
      filter_upwards with x
      simp only [Real.norm_of_nonneg (show 0 ≤ ‖val Ω v x‖^4 by positivity)]
      exact vector_four _
    refine ⟨hu,?_⟩
    rw [← integral_add hi hj, ← integral_const_mul]
    exact integral_mono hu ht (fun x => vector_four _)
  refine ⟨by positivity,fun v => (major v).1,?_⟩
  intro v
  have hv : ‖v‖ ≤ ‖R‖ * ‖curl Ω v‖ := by
    have heq : R (curl Ω v) = v := reconstruction_curl h.curl_bijective _
    exact (congrArg norm heq).symm.le.trans (R.le_opNorm _)
  refine (major v).2.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (he v 0).2 (he v 1).2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  change _ ≤ (2 * C * ‖R‖ * ‖val Ω v‖ * ‖curl Ω v‖)^2
  rw [show 2 * C * ‖R‖ * ‖val Ω v‖ * ‖curl Ω v‖ =
    2 * (C * ‖val Ω v‖ * (‖R‖ * ‖curl Ω v‖)) by ring,← two_mul]
  conv_rhs => rw [mul_pow]
  rw [← mul_assoc, ← sq]
  gcongr

end VelocityInterpolation

/-- The velocity inequality follows from the geometric hypotheses alone. -/
theorem Domain.velocity_interpolation (h : Domain Ω Γ) :
    ∃ K, Nonempty (VelocityInterpolation Ω K) := by
  obtain ⟨C,hC,hl⟩ := atlas_lady (region_open h.isOpen) (region_bounded h.bounded)
    h.graphBoundary
  refine ⟨_,⟨VelocityInterpolation.of_component_four h (C := 2*C) (by positivity) ?_⟩⟩
  intro v i
  let a : Vec → ℝ := fun x => val Ω v (vectorEquiv.symm x) i
  let G := componentGradient v i
  let μ := volume.restrict (region Ω)
  obtain ⟨hi,hq⟩ := hl a G ((velocity_memLp h.isOpen (val Ω v)).eval_piLp i)
    (componentGradient_mem h.isOpen v i) (componentGradient_weak h.isOpen v i)
  have hi' := ((coord_volume h.isOpen).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← coord_integral h.isOpen] at hq
  simp only [Function.comp_def,a,vectorEquiv.symm_apply_apply] at hi' hq
  refine ⟨hi',hq.trans ?_⟩
  have ha : (eLpNorm a 2 μ).toReal ≤ ‖val Ω v‖ := component_L2_le h.isOpen (val Ω v) i
  have hG : (eLpNorm G 2 μ).toReal ≤ ‖v‖ := componentGradient_L2_le h.isOpen v i
  have hsum : (eLpNorm a 2 μ).toReal + (eLpNorm G 2 μ).toReal ≤ 2 * ‖v‖ := by
    rw [two_mul]
    exact add_le_add (ha.trans (norm_val_le Ω v)) hG
  rw [show 2*C * ‖val Ω v‖ * ‖v‖ = C * ‖val Ω v‖ * (2 * ‖v‖) by ring]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hsum (by positivity) (by positivity)) 2

end LocalizedBoundary
