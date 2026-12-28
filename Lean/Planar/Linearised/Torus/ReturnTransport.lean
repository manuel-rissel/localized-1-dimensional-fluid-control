module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.VelocityEquation
public import Planar.Linearised.WallDerivativeProduct
public import Mathlib.Analysis.ODE.Gronwall

/-! # Testing the periodic evolution on a subinterval

For a differentiable curve with smooth spatial slices we pass to
coordinates at the insertion time. The two transported curves satisfy
the same bounded linear equation. The estimate works on the entire
closed interval, even when the two times coincide.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory Filter FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth)
open scoped ContDiff Topology
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 800000

/-- Differentiation with the observation time held fixed. -/
theorem transport_product (s t : I) (w : ℝ → Scalar) (d : Scalar)
    (hw : HasDerivAt w d t) (v : SmoothField) (he : w t = scalar 0 (ofSmooth 0 v)) :
    HasDerivWithinAt (fun r => A.flow.transport.op s (A.flow.transport.clip r) (w r))
      (A.flow.transport.op s t (d + scalar 0 (A.advection 0 t (ofSmooth 1 v))))
      (Icc 0 S) t := by
  let T := A.flow.transport
  let M : Perturbation S Scalar := {
    op := T.op s
    strong := T.strong.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    bound := T.bound
    nonneg := T.nonneg
    estimate := T.estimate s }
  have hd := (scalar 0).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
    (A.forward_derivative 0 s t (ofSmooth 1 v))
  change HasDerivWithinAt (fun r => scalar 0 ((A.transport 0).op s (T.clip r)
    (RealSobolevScale.lower 0 1 (Nat.le_succ 0) (ofSmooth 1 v))))
    (scalar 0 ((A.transport 0).op s t (A.advection 0 t (ofSmooth 1 v)))) (Icc 0 S) t at hd
  simp only [RealSobolevScale.lower_ofSmooth,A.transport_scalar,← he] at hd
  have h := Perturbation.product_rule T.time M hw.hasDerivWithinAt hd
  rw [projIcc_of_mem T.time t.property] at h
  rw [map_add]
  exact h

/-- Uniqueness for transported derivatives. No equation before the
insertion time is required of the comparison curve. -/
theorem homogeneous_identification (s b : I) (hle : s ≤ b) (w : ℝ → Scalar)
    (hd : ∀ t : I, s ≤ t → t ≤ b →
      HasDerivWithinAt (fun r => A.flow.transport.op s (A.flow.transport.clip r) (w r))
        (A.flow.transport.op s t (-((perturbation A.path).op t (w t)))) (Icc 0 S) t) :
    w b = A.solution (w s) 0 (s,b) := by
  let T := A.flow.transport
  let N := perturbation A.path
  let z := fun t => A.solution (w s) 0 (s,t)
  let e := fun r : ℝ => w r - z (T.clip r)
  let u := fun r => T.op s (T.clip r) (e r)
  let d := fun r => T.op s (T.clip r) (-(N.op (T.clip r) (e r)))
  have hz : T.Mild N (w s) 0 s z := A.equation_A_17 _ _ _
  have hh (r : ℝ) (hr : r ∈ Icc (s:ℝ) b) : HasDerivWithinAt u (d r) (Icc 0 S) r := by
    let t : I := ⟨r,s.property.1.trans hr.1,hr.2.trans b.property.2⟩
    have h := (hd t hr.1 hr.2).sub (hz.material_derivative A.flow.laws s t)
    have he : d r = T.op s t (-(N.op t (w t))) - T.op s t (0 - N.op t (z t)) := by
      change T.op s (T.clip t) (-(N.op (T.clip t) (w t - z (T.clip t)))) = _
      simp only [Kernel.clip_eq,map_sub,map_neg,map_zero]
      abel
    rw [he]
    simpa only [u,e,T,N,ContinuousMap.zero_apply,map_sub,map_zero,Pi.sub_def] using h
  have hsub : Icc (s:ℝ) b ⊆ Icc (0:ℝ) S := Icc_subset_Icc s.property.1 b.property.2
  have hc : ContinuousOn u (Icc (s:ℝ) b) :=
    fun r hr => (hh r hr).continuousWithinAt.mono hsub
  have hu (r : ℝ) (hr : r ∈ Ico (s:ℝ) b) : HasDerivWithinAt u (d r) (Ici r) r :=
    (hh r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr.2) ((Icc_subset_Icc hr.1 le_rfl).trans hsub))
  have hi : u s = 0 := by
    simp only [u,e,Kernel.clip_eq,hz.initial A.flow.laws,sub_self,map_zero]
  have hm (r : ℝ) (_ : r ∈ Ico (s:ℝ) b) : ‖d r‖ ≤ N.bound * ‖u r‖ := by
    simp only [d,u,T,A.isometry,norm_neg]
    exact ((N.op _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (N.estimate _) (norm_nonneg _))
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc hu hi hm
    b (right_mem_Icc.mpr (show (s:ℝ) ≤ b from hle))
  have hb : ‖u b‖ = 0 := by rw [h0,norm_zero]
  simp only [u,T,A.isometry,e,Kernel.clip_eq,norm_eq_zero,sub_eq_zero] at hb
  exact hb

end Planar.Linearised.Periodic.Operators
