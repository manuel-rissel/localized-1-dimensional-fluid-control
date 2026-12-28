module
public import SingleControl.Theorems.CalibrationLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The separable time and wall term in the actual product L² space -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {L : ℝ} {μ : Measure ℝ}

/-- Time times full arclength measure, prior to taking weak limits. -/
abbrev WallSpaceTime (μ : Measure ℝ) (L : ℝ) :=
  Lp ℝ 2 (μ.prod (volume.restrict (Ico (0:ℝ) L)))

theorem wall_tensor_mem (u : Lp ℝ 2 μ) (w : Wall L) :
    MemLp (fun z : ℝ × ℝ => u z.1 * w z.2) 2
      (μ.prod (volume.restrict (Ico (0:ℝ) L))) := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hw := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  apply (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable u).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable w).comp_measurable measurable_snd)).aestronglyMeasurable).mpr
  simpa only [Pi.mul_apply,Function.comp_apply,norm_mul,mul_pow] using hu.mul_prod hw

def rawWallTensor (u : Lp ℝ 2 μ) (w : Wall L) : WallSpaceTime μ L :=
  (wall_tensor_mem u w).toLp _

theorem raw_wall_tensor_ae (u : Lp ℝ 2 μ) (w : Wall L) :
    ⇑(rawWallTensor u w) =ᵐ[μ.prod (volume.restrict (Ico (0:ℝ) L))]
      fun z => u z.1 * w z.2 := (wall_tensor_mem u w).coeFn_toLp

variable [SFinite μ]

theorem raw_wall_tensor_norm (u : Lp ℝ 2 μ) (w : Wall L) :
    ‖rawWallTensor u w‖ = ‖u‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Lp.norm_sq_eq_integral_norm_sq,Lp.norm_sq_eq_integral_norm_sq,
    Lp.norm_sq_eq_integral_norm_sq,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [raw_wall_tensor_ae u w] with z hz
  rw [hz,norm_mul,mul_pow]

def wallTensorLinear (u : Lp ℝ 2 μ) : Wall L →ₗ[ℝ] WallSpaceTime μ L where
  toFun := rawWallTensor u
  map_add' w e := by
    apply Lp.ext
    filter_upwards [raw_wall_tensor_ae u (w+e),raw_wall_tensor_ae u w,raw_wall_tensor_ae u e,
      Lp.coeFn_add (rawWallTensor u w) (rawWallTensor u e),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add w e)] with z hn hw he hs ha
    rw [hn,hs,Pi.add_apply,hw,he,ha,Pi.add_apply,mul_add]
  map_smul' c w := by
    apply Lp.ext
    filter_upwards [raw_wall_tensor_ae u (c • w),raw_wall_tensor_ae u w,
      Lp.coeFn_smul c (rawWallTensor u w),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c w)] with z hn hw hs ha
    rw [hn,RingHom.id_apply,hs,Pi.smul_apply,hw,ha,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- For fixed temporal coefficient, taking the product with a wall correction
is a bounded linear map into the spatial and temporal product space. -/
def wallTensor (u : Lp ℝ 2 μ) : Wall L →L[ℝ] WallSpaceTime μ L :=
  (wallTensorLinear u).mkContinuous ‖u‖ (fun w => (raw_wall_tensor_norm u w).le)

theorem wallTensor_ae (u : Lp ℝ 2 μ) (w : Wall L) :
    ⇑(wallTensor u w) =ᵐ[μ.prod (volume.restrict (Ico (0:ℝ) L))]
      fun z => u z.1 * w z.2 := raw_wall_tensor_ae u w

theorem wallTensor_norm (u : Lp ℝ 2 μ) (w : Wall L) :
    ‖wallTensor u w‖ = ‖u‖ * ‖w‖ := raw_wall_tensor_norm u w

theorem wallTensor_sub (u v : Lp ℝ 2 μ) (w : Wall L) :
    wallTensor (u-v) w = wallTensor u w - wallTensor v w := by
  apply Lp.ext
  filter_upwards [wallTensor_ae (u-v) w,wallTensor_ae u w,wallTensor_ae v w,
    Lp.coeFn_sub (wallTensor u w) (wallTensor v w),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u v)] with z hn hu hv hs ha
  rw [hn,hs,Pi.sub_apply,hu,hv,ha,Pi.sub_apply,sub_mul]

end SingleControl.Calibration
