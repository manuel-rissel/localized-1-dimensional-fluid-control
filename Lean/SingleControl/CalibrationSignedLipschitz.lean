module
public import SingleControl.CalibrationSamples
public import SingleControl.MeshPriorValues
public import SingleControl.CalibrationSlotVariation
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform test estimates for the sampled signed drift -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

theorem Cut.sample_lip {R : ℝ} (q : Cut dom T Δ γ h β C p l G B)
    (hw : Weights h R R p q.S) (t : ℝ) (d e : Scalar (interior A)) :
    |signedSamples p q.σ q.Z t d - signedSamples p q.σ q.Z t e| ≤
      C*(2*R)*‖d-e‖ := by
  rw [signedSamples,signedSamples,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.sum_peak q.nn)
    (norm_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let J := times (p i).stop (p i).r
  let I := Ioc (0:ℝ) t ∩ J
  have hm : I ⊆ J := inter_subset_right
  have he : IntegrableOn (fun t => ‖q.σ i t‖) J := (q.signal i).norm.integrableOn_Icc
  have hr (x : Scalar (interior A)) : IntegrableOn (fun r => q.σ i r * ⟪q.Z r,x⟫_ℝ) I := by
    have ha : IntegrableOn (fun r => ⟪q.Z r,x⟫_ℝ) J := by
      have hq : MemLp q.Z 2 (time T) :=
        ((curl (interior A)).comp_memLp' (Lp.memLp q.jet)).ae_eq q.graph.choose_spec.1
      have hu : IntegrableOn q.Z (Icc 0 T) := hq.integrable (by norm_num)
      exact (hu.mono_set (slot_in_time q.packed i)).inner_const _
    have ht := ha.mul_continuousOn (q.signal i).continuousOn isCompact_Icc
    simpa only [mul_comm (q.σ i _)] using ht.mono_set hm

  have hs : (∫ r in I, ‖q.σ i r‖) ≤ C*h :=
    (setIntegral_mono_set he (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun r => (fun hx : r ∈ I => hm hx))).trans (q.budget i)
  rw [← integral_sub (hr d) (hr e),← Real.norm_eq_abs,← mul_assoc C h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (q.nonneg i)) (norm_nonneg _))
  rw [← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le (((he.mono_set hm).mul_const _).mul_const _) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hm (q.samples i)] with r hy
  rw [← mul_sub,← inner_sub_right,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) (norm_nonneg _)

end SingleControl.Calibration
