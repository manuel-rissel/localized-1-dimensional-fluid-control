module
public import SingleControl.CalibrationPairing
public import SingleControl.ConeFrameFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A full-period trace estimate in the tubular chart -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

theorem norm_normal_action (f : Frame L) (s : ℝ) (D : Plane →L[ℝ] Vec) :
    ‖D (f.n s)‖ ≤ ‖D (axis 0)‖ + ‖D (axis 1)‖ := by
  have hn := normal_norm f s
  rw [Prod.norm_def,max_le_iff] at hn
  have he : f.n s = (f.n s).1 • axis 0 + (f.n s).2 • axis 1 := by
    ext <;> simp [axis]
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hn.1)
    (mul_le_of_le_one_left (norm_nonneg _) hn.2)

def squareJet (u : Plane → Vec) (x : Plane) :=
  ‖u x‖^2 + ‖fderiv ℝ u x (axis 0)‖^2 + ‖fderiv ℝ u x (axis 1)‖^2

theorem squareJet_nn (u : Plane → Vec) (x : Plane) : 0 ≤ squareJet u x := by
  unfold squareJet
  positivity

theorem squareJet_cont (hu : ContDiff ℝ ∞ u) : Continuous (squareJet u) := by
  have hd := hu.continuous_fderiv (by simp)
  unfold squareJet
  exact ((hu.continuous.norm.pow 2).add
    ((hd.clm_apply continuous_const).norm.pow 2)).add
      ((hd.clm_apply continuous_const).norm.pow 2)

def normalRate (f : Frame L) (u : Plane → Vec) (δ s d : ℝ) :=
  ‖u (f.chart s d)‖^2 +
    (d-δ)*(2*⟪u (f.chart s d), fderiv ℝ u (f.chart s d) (-f.n s)⟫_ℝ)

theorem rate_le (tube : Tube f A E δ) (u : Plane → Vec) (s : ℝ) (hd : d ∈ Icc 0 δ) :
    normalRate f u δ s d ≤ 6*(f.J s d*squareJet u (f.chart s d)) := by
  let x := f.chart s d
  let D := fderiv ℝ u x
  have hx : |d-δ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hd.1,hd.2,tube.small]
  have hu : (d-δ)*(2*⟪u x,D (-f.n s)⟫_ℝ) ≤
      2*(‖u x‖*(‖D (axis 0)‖+‖D (axis 1)‖)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    refine (mul_le_of_le_one_left (by positivity) hx).trans ?_
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
    rw [map_neg,norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_normal_action f s D) (norm_nonneg _)
  have hh : normalRate f u δ s d ≤ 3*squareJet u x := by
    change ‖u x‖^2 + (d-δ)*(2*⟪u x,D (-f.n s)⟫_ℝ) ≤
      3*(‖u x‖^2 + ‖D (axis 0)‖^2 + ‖D (axis 1)‖^2)
    nlinarith only [hu,sq_nonneg (‖u x‖ - ‖D (axis 0)‖),
      sq_nonneg (‖u x‖ - ‖D (axis 1)‖),sq_nonneg ‖D (axis 0)‖,sq_nonneg ‖D (axis 1)‖]
  linarith only [hh,mul_le_mul_of_nonneg_right (Motion.jac_lower tube hd s) (squareJet_nn u x)]

theorem line_trace (tube : Tube f A E δ) (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    δ*‖u (f.point s)‖^2 ≤
      6*∫ d in Ioo (0:ℝ) δ, f.J s d*squareJet u (f.chart s d) := by
  have hd (z : ℝ) :
      HasDerivAt (fun y => (y-δ)*‖u (f.chart s y)‖^2) (normalRate f u δ s z) z := by
    have h := (hu.differentiable (by simp) (f.chart s z)).hasFDerivAt.comp_hasDerivAt z (f.dd s z)
    simpa only [normalRate,one_mul,Function.comp_apply] using!
      ((hasDerivAt_id' z).sub_const δ).fun_mul h.norm_sq

  have h₀ : Continuous (f.chart s) := by unfold Frame.chart; fun_prop
  have hj : Continuous (f.J s) := by unfold Frame.J; fun_prop
  have h₁ := (hu.continuous_fderiv (by simp)).comp h₀
  have hc : Continuous (normalRate f u δ s) :=
    (((hu.continuous.comp h₀).norm.pow 2).add ((continuous_id.sub continuous_const).mul
      (continuous_const.mul ((hu.continuous.comp h₀).inner
        (h₁.clm_apply continuous_const)))))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) (hc.intervalIntegrable 0 δ)
  rw [intervalIntegral.integral_of_le tube.depth.le,integral_Ioc_eq_integral_Ioo,
    sub_self,zero_mul,zero_sub,zero_sub,Frame.at_wall,neg_mul,neg_neg] at he
  rw [← he,← integral_const_mul]
  exact setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (((hj.mul ((squareJet_cont hu).comp h₀)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).const_mul _) measurableSet_Ioo
    fun _ h => rate_le tube u s (Ioo_subset_Icc_self h)

end SingleControl.Calibration
