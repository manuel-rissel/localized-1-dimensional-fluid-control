module
public import Boundary.BoundedMultiplier
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# The pointwise bound for a multiplication operator

Test the operator on each indicator of finite measure. Its norm bound
gives a nonnegative integral of ‖A‖² − ‖u‖² on every such set, hence the
same inequality almost everywhere.
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem multiplier_norm {Ω : Set Plane} (A : Scalar Ω →L[ℝ] H Ω) (u : H Ω)
    (he : ∀ f : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω, A f y = f y • u y) :
    ∀ᵐ y ∂volume.restrict Ω, ‖u y‖ ≤ ‖A‖ := by
  let μ := volume.restrict Ω
  have hu : Integrable (fun y => ‖u y‖^2) μ := (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hp : 0 ≤ᵐ[μ] fun y => ‖A‖^2 - ‖u y‖^2 := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun _ _ hs => (integrableOn_const hs.ne).sub hu.integrableOn) ?_
    intro s hs hμ
    let f : Scalar Ω := indicatorConstLp 2 hs hμ.ne (1 : ℝ)
    have hf : ⇑f =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have hb : ‖A f‖^2 ≤ ‖A‖^2 * ‖f‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm f) _
    refine (sub_nonneg.mpr hb).trans_eq ?_
    have hi : Integrable (fun y => ‖f y‖^2) μ := (Lp.memLp f).integrable_norm_pow (by norm_num)
    have hj : Integrable (fun y => ‖A f y‖^2) μ :=
      (Lp.memLp (A f)).integrable_norm_pow (by norm_num)
    rw [Lp.norm_sq_eq_integral_norm_sq f,Lp.norm_sq_eq_integral_norm_sq (A f),
      ← integral_const_mul,← integral_sub (hi.const_mul _) hj,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hf,he f] with y hy hy'
    rw [hy',hy]
    by_cases h : y ∈ s <;> simp [h]
  filter_upwards [hp] with y hy
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hy)

end LocalizedBoundary
