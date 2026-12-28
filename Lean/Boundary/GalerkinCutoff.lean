module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteGalerkinODE
public import Boundary.BalanceChain

/-!
# A bounded drift for rough forcing

Multiply the dissipative and transport terms by the same scalar cutoff.
This preserves cancellation and dissipation. Subtracting the primitive
of the forcing leaves an equation with a globally bounded Lipschitz drift.
-/
@[expose] public section
noncomputable section
namespace FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem

open Set Metric MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def load (P : VariationalGalerkinProblem W) (t : ℝ) :=
  (InnerProductSpace.toDual ℝ W).symm (P.forcing t)

def drift (P : VariationalGalerkinProblem W) (x : W) :=
  (InnerProductSpace.toDual ℝ W).symm
    (- P.system.diffusion x - P.system.convection x x)

theorem rhs_split (P : VariationalGalerkinProblem W) (t : ℝ) (x : W) :
    P.rhs t x = P.load t + P.drift x := by
  rw [rhs,load,drift,← map_add,← add_sub_assoc,← sub_eq_add_neg]

theorem load_memLp {P : VariationalGalerkinProblem W} {b : ℝ}
    (hf : MemLp P.forcing 2 (volume.restrict (Icc 0 b))) :
    MemLp P.load 2 (volume.restrict (Icc 0 b)) :=
  hf.continuousLinearMap_comp
    (InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem drift_norm (P : VariationalGalerkinProblem W) {R : ℝ} (x : W) (hx : ‖x‖ ≤ R) :
    ‖P.drift x‖ ≤ ‖P.system.diffusion‖ * R + P.system.convectionBound * R ^ 2 := by
  have hr := (norm_nonneg _).trans hx
  rw [drift,LinearIsometryEquiv.norm_map]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (P.system.diffusion.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · rw [sq,← mul_assoc]
    have hn := P.system.convectionBound_nonneg
    apply (P.system.convection_norm_le x x).trans
    gcongr

theorem drift_diff (P : VariationalGalerkinProblem W) {R : ℝ} {x y : W}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖P.drift x - P.drift y‖ ≤
      (‖P.system.diffusion‖ + 2 * P.system.convectionBound * R) * ‖x - y‖ := by
  let D := P.system.diffusion
  let B := P.system.convection
  have he : -D x - B x x - (-D y - B y y) =
      -D (x-y) - (B x (x-y) + B (x-y) y) := by
    ext z
    simp only [map_sub, sub_apply, neg_apply, add_apply]
    ring
  rw [drift,drift,← map_sub, LinearIsometryEquiv.norm_map,he]
  refine ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
  rw [norm_neg]
  have hn := P.system.convectionBound_nonneg
  refine (add_le_add (P.system.diffusion.le_opNorm _) (add_le_add
      (P.system.convection_norm_le x _) (P.system.convection_norm_le _ y))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hx (mul_nonneg hn (norm_nonneg (x-y)))
  have h₂ := mul_le_mul_of_nonneg_left hy (mul_nonneg hn (norm_nonneg (x-y)))
  linarith

section Cut
omit [InnerProductSpace ℝ W] [CompleteSpace W]

def cut (R : ℝ) (x : W) := max 0 (min 1 (R + 1 - ‖x‖))

theorem cut_le (R : ℝ) (x : W) : cut R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cut_nonneg (R : ℝ) (x : W) : 0 ≤ cut R x := le_max_left _ _

theorem cut_one {R : ℝ} {x : W} (h : ‖x‖ ≤ R) : cut R x = 1 := by
  rw [cut,min_eq_left (by linarith : 1 ≤ R + 1 - ‖x‖),max_eq_right zero_le_one]

theorem cut_zero {R : ℝ} {x : W} (h : R + 1 ≤ ‖x‖) : cut R x = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem cut_lip (R : ℝ) (x y : W) : |cut R x - cut R y| ≤ ‖x-y‖ := by
  have he := abs_norm_sub_norm_le x y
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have h₃ := norm_nonneg (x-y)
  apply abs_le.mpr
  unfold cut
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

end Cut

def boundedDrift (P : VariationalGalerkinProblem W) (R : ℝ) (x : W) :=
  cut R x • P.drift x

def bound (P : VariationalGalerkinProblem W) (R : ℝ) :=
  ‖P.system.diffusion‖ * (R+1) + P.system.convectionBound * (R+1)^2

def rate (P : VariationalGalerkinProblem W) (R : ℝ) :=
  ‖P.system.diffusion‖ + 2 * P.system.convectionBound * (R+1) + P.bound R

omit [CompleteSpace W] in
theorem bound_nonneg (P : VariationalGalerkinProblem W) {R : ℝ} (hr : 0 ≤ R) :
    0 ≤ P.bound R := by
  have := P.system.convectionBound_nonneg
  unfold bound
  positivity

omit [CompleteSpace W] in
theorem rate_nonneg (P : VariationalGalerkinProblem W) {R : ℝ} (hr : 0 ≤ R) :
    0 ≤ P.rate R := by
  have := P.system.convectionBound_nonneg
  have := P.bound_nonneg hr
  unfold rate
  positivity

theorem norm_boundedDrift (P : VariationalGalerkinProblem W) {R : ℝ} (hr : 0 ≤ R) (x : W) :
    ‖P.boundedDrift R x‖ ≤ P.bound R := by
  rcases le_total ‖x‖ (R+1) with hx | hx
  · rw [boundedDrift,norm_smul_of_nonneg (cut_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le R x)).trans (P.drift_norm x hx)
  · rw [boundedDrift,cut_zero hx,zero_smul,norm_zero]
    exact P.bound_nonneg hr

private theorem boundedDrift_diff_small (P : VariationalGalerkinProblem W)
    {R : ℝ} (hr : 0 ≤ R) {x y : W} (hx : ‖x‖ ≤ ‖y‖) :
    ‖P.boundedDrift R x - P.boundedDrift R y‖ ≤ P.rate R * ‖x-y‖ := by
  have hh := P.system.convectionBound_nonneg
  have hk : 0 ≤ ‖P.system.diffusion‖ + 2 * P.system.convectionBound * (R+1) := by positivity
  by_cases h : ‖x‖ ≤ R+1
  · have he : P.boundedDrift R x - P.boundedDrift R y =
        cut R y • (P.drift x - P.drift y) + (cut R x - cut R y) • P.drift x := by
      rw [boundedDrift,boundedDrift,smul_sub,sub_smul]
      abel
    rw [he,rate,add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rcases le_total ‖y‖ (R+1) with hy | hy
      · rw [norm_smul_of_nonneg (cut_nonneg _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le R y)).trans (P.drift_diff h hy)
      · rw [cut_zero hy,zero_smul,norm_zero]
        exact mul_nonneg hk (norm_nonneg _)
    · rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul (P.drift_norm x h) (cut_lip _ _ _) (abs_nonneg _) (P.bound_nonneg hr)
  · have hh' := le_of_not_ge h
    rw [boundedDrift,boundedDrift,cut_zero hh',cut_zero (hh'.trans hx),zero_smul,zero_smul,
      sub_self,norm_zero]
    exact mul_nonneg (P.rate_nonneg hr) (norm_nonneg _)

theorem boundedDrift_lipschitz (P : VariationalGalerkinProblem W)
    {R : ℝ} (hr : 0 ≤ R) : LipschitzWith ⟨P.rate R,P.rate_nonneg hr⟩ (P.boundedDrift R) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact P.boundedDrift_diff_small hr h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact P.boundedDrift_diff_small hr h

end FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinProblem
