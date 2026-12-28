module

public import SingleControl.Theorems.AuxiliaryResidual

/-! # Joint smoothness of corrected fields and their residuals -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.SmoothReturn
open FlowAnalysis.ViscousProfiles (negativeLaplacian scalarNegativeLaplacian)
open FlowAnalysis.PhysicalStress (transport)
open scoped Topology ContDiff

variable {D w J : ℝ → Plane → Plane}

theorem primitive_joint (h : Smooth D) (s : ℝ) : Smooth (primitive D s) := by
  let f : (ℝ × Plane) × ℝ → Plane := fun z => D ((z.1.1-s)*z.2+s) z.1.2
  have hf : ContDiff ℝ ∞ f := h.comp
    (show ContDiff ℝ ∞ (fun z : (ℝ × Plane) × ℝ => ((z.1.1-s)*z.2+s,z.1.2)) by fun_prop)
  have he : Function.uncurry (primitive D s) = fun z : ℝ × Plane =>
      (z.1-s) • ∫ r in Icc (0:ℝ) 1, f (z,r) := by
    funext z
    rcases z with ⟨t,x⟩
    simp only [f,Function.uncurry_apply_pair,primitive,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero,mul_one,zero_add,sub_add_cancel] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun u => D u x) (t-s) s).symm
  unfold Smooth
  rw [he]
  exact (contDiff_fst.sub contDiff_const).smul (smooth_integral isCompact_Icc hf)

theorem spatial_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Plane → E} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ (u p.1) p.2) := by
  have he : (fun p : ℝ × Plane => fderiv ℝ (u p.1) p.2) =
      fun p => (fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
    funext p
    exact ((hu.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id p.2))).fderiv
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem scalar_lap_joint {u : ℝ → Plane → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => scalarNegativeLaplacian (u p.1) p.2) := by
  have hd (v : Plane) : ContDiff ℝ ∞ (fun p : ℝ × Plane =>
      fderiv ℝ (fun x => fderiv ℝ (u p.1) x v) p.2 v) :=
    (spatial_joint (u := fun t x => fderiv ℝ (u t) x v)
      ((spatial_joint hu).clm_apply contDiff_const)).clm_apply contDiff_const
  exact ((hd (1,0)).add (hd (0,1))).neg

theorem lap_joint (h : Smooth J) :
    Smooth (fun t => negativeLaplacian (J t)) :=
  (scalar_lap_joint (u := fun t x => (J t x).1) h.fst).prodMk
    (scalar_lap_joint (u := fun t x => (J t x).2) h.snd)

theorem transport_joint (hw : Smooth w) (hJ : Smooth J) :
    Smooth (fun t => transport (w t) (J t)) :=
  (spatial_joint hJ).clm_apply hw

theorem change_joint (hw : Smooth w) (hJ : Smooth J) (ν : ℝ) :
    Smooth (fun t => changeField ν (w t) (J t)) :=
  ((((lap_joint hJ).const_smul ν).add (transport_joint hw hJ)).add
    (transport_joint hJ hw)).sub (transport_joint hJ hJ)

end SingleControl.Theorems.Auxiliary
