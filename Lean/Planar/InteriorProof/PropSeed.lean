module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropConvection
public import Planar.Field
public import FlowAnalysis.TestPrimitive
public import FlowAnalysis.GreenLogarithm

/-!
# Stream of the compact circular seed

The primitive is normalized at the outer edge of the disk. Its sign and
support give the hypotheses for generating local tests by translation.
Its Laplacian is radial, hence constant along the circular motion.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology ContDiff

namespace Seed
open Profile (spin)
open Moments

theorem sq_smooth : ContDiff ℝ ∞ Profile.sq :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

theorem radial_part {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v x : Plane) :
    part v (f ∘ Profile.sq) x = deriv f (Profile.sq x) * (2*x.1*v.1 + 2*x.2*v.2) := by
  have hsq : HasFDerivAt Profile.sq
      ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    FlowAnalysis.GreenLogarithm.squareRadius_hasFDerivAt x
  rw [part,((hf (Profile.sq x)).hasDerivAt.comp_hasFDerivAt x hsq).fderiv]
  simp
  ring

def stream (R : ℝ) := primitive (R^2) (fun t => seedCoefficient R t / 2) ∘ Profile.sq

theorem stream_smooth (R : ℝ) : ContDiff ℝ ∞ (stream R) :=
  (primitive_contDiff ((seedCoefficient_contDiff R).div_const 2) _).comp sq_smooth

theorem stream_fields (R : ℝ) :
    part (1,0) (stream R) = (seedCoefficient R ∘ Profile.sq) * Prod.fst ∧
    part (0,1) (stream R) = (seedCoefficient R ∘ Profile.sq) * Prod.snd := by
  have hc := (seedCoefficient_contDiff R).div_const 2
  have hd := (primitive_contDiff hc (R^2)).differentiable (by simp)
  constructor <;> funext x <;>
    rw [stream,radial_part hd,primitive_deriv hc.continuous] <;> simp <;> ring

theorem stream_field (R : ℝ) (x : Plane) :
    Extension.field (stream R) x = spin (seedCoefficient R) x := by
  change (-(part (0,1) (stream R) x),part (1,0) (stream R) x) = _
  rw [(stream_fields R).1,(stream_fields R).2]
  simp [spin]

theorem radial_lap (R : ℝ) :
    lap (stream R) = (fun t => 2 * seedCoefficient R t + 2*t*deriv (seedCoefficient R) t) ∘ Profile.sq := by
  have hg := seedCoefficient_contDiff R
  have h := hg.comp sq_smooth
  rw [lap,(stream_fields R).1,(stream_fields R).2,
    part_mul _ h contDiff_fst,part_mul _ h contDiff_snd]
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,radial_part (hg.differentiable (by simp)),Function.comp_apply]
  simp [part,Profile.sq,(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
  ring

theorem self_zero (R : ℝ) : selfCurl (stream R) = 0 := by
  have hg := seedCoefficient_contDiff R
  have h : ContDiff ℝ ∞ (fun t => 2 * seedCoefficient R t + 2*t*deriv (seedCoefficient R) t) :=
    (contDiff_const.mul hg).add ((contDiff_const.mul contDiff_id).mul
      (contDiff_infty_iff_deriv.mp hg).2)
  funext x
  rw [selfCurl_eq,radial_lap,(stream_fields R).1,(stream_fields R).2,
    radial_part (h.differentiable (by simp)),radial_part (h.differentiable (by simp))]
  simp
  ring

theorem stream_zero {R : ℝ} {x : Plane} (hx : R^2 ≤ Profile.sq x) : stream R x = 0 := by
  unfold stream Function.comp primitive
  calc
    _ = ∫ _t in R^2..Profile.sq x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      simp [seedCoefficient_zero ht.1]
    _ = 0 := by simp

theorem stream_nonpos (R : ℝ) (x : Plane) : stream R x ≤ 0 := by
  rcases le_total (R^2) (Profile.sq x) with hx|hx
  · exact (stream_zero hx).le
  unfold stream Function.comp primitive
  rw [intervalIntegral.integral_symm,neg_nonpos]
  exact intervalIntegral.integral_nonneg_of_forall hx fun t =>
    div_nonneg (seedCoefficient_nonneg R t) (by norm_num)

theorem stream_neg {R : ℝ} (hR : 0 < R) : stream R 0 < 0 := by
  have h : Profile.sq 0 < R^2 := by simpa [Profile.sq] using sq_pos_of_pos hR
  unfold stream Function.comp primitive
  rw [intervalIntegral.integral_symm,neg_lt_zero]
  apply intervalIntegral.integral_pos h ((seedCoefficient_contDiff R).div_const 2).continuous.continuousOn
  · exact fun t _ => div_nonneg (seedCoefficient_nonneg R t) (by norm_num)
  · exact ⟨_,left_mem_Icc.mpr h.le,div_pos (seedCoefficient_pos h) (by norm_num)⟩

theorem stream_support {R : ℝ} {x : Plane} (hx : x ∈ tsupport (stream R)) : Profile.sq x ≤ R^2 :=
  closure_minimal (s := Function.support (stream R)) (t := {z | Profile.sq z ≤ R^2})
    (fun _ h => (lt_of_not_ge fun ht => h (stream_zero ht)).le)
    (isClosed_le sq_smooth.continuous continuous_const) hx

theorem stream_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (stream R) := by
  apply (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  have h := stream_support hx
  rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold Profile.sq at h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) hR.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) hR.le⟩

end Seed

theorem seed_stream {R : ℝ} (hR : 0 < R) :
    ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ x, k x ≤ 0) ∧ k 0 < 0 ∧
      (∀ x ∈ tsupport k, Profile.sq x ≤ R^2) ∧
      (∀ x, Extension.field k x = Profile.spin (seedCoefficient R) x) :=
  ⟨Seed.stream R,Seed.stream_smooth R,Seed.stream_compact hR,Seed.stream_nonpos R,
    Seed.stream_neg hR,fun _ => Seed.stream_support,Seed.stream_field R⟩

end Planar.Interior
