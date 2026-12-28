module
public import SingleControl.WavePacketDepthUnit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Uniform depth synthesis on the closed half-line -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Filter
open scoped ContDiff Topology

/-- The exponent ladder with prescribed first term and spacing two. -/
inductive DepthPoly (q : ℤ) : (ℝ → ℝ) → Prop
  | basic (a : ℝ) (m : ℕ) : DepthPoly q (fun D => a * Real.exp (-((q:ℝ) + 2 * m) * D))
  | add {g h : ℝ → ℝ} : DepthPoly q g → DepthPoly q h → DepthPoly q (g + h)

theorem DepthPoly.smooth {q : ℤ} {g : ℝ → ℝ} (hg : DepthPoly q g) : ContDiff ℝ ∞ g := by
  induction hg with
  | basic => fun_prop
  | add _ _ ih ik => exact ih.add ik

namespace UnitDepth
open Real

variable {f p : ℝ → ℝ} {q y δ D : ℝ}

/-- Divide by the first exponential in the ladder, in the new variable. -/
def divide (q : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  if 0 < y then exp (q * (-log y / 2)) * f (-log y / 2) else 0

theorem divide_smooth (q : ℝ) (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : ∀ D ≥ R, f D = 0) :
    ContDiff ℝ ∞ (divide q f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : 0 < y
  · have hd : ContDiffAt ℝ ∞ (fun x => -log x / 2) y :=
      (Real.contDiffAt_log.mpr hy.ne').neg.div_const 2
    have h : ContDiffAt ℝ ∞ (fun x => exp (q * (-log x / 2)) * f (-log x / 2)) y :=
      (contDiffAt_const.mul hd).exp.mul (hf.contDiffAt.comp y hd)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with x hx
    simp only [divide, ite_eq_left hx]
  · have h : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) y := contDiffAt_const
    refine h.congr_of_eventuallyEq ?_
    have hy' : y < exp (-2*R) := (le_of_not_gt hy).trans_lt (exp_pos _)
    filter_upwards [gt_mem_nhds hy'] with x hx
    by_cases hx' : 0 < x
    · have hb : R ≤ -log x / 2 := by linarith [(log_lt_iff_lt_exp hx').mpr hx]
      simp only [divide, ite_eq_left hx',hR _ hb,mul_zero]
    · simp only [divide, ite_eq_right hx']

/-- Restore the first exponential after changing back to depth. -/
def pull (q : ℝ) (p : ℝ → ℝ) (D : ℝ) := exp (-q*D) * p (exp (-2*D))

theorem pull_divide (q : ℝ) (f : ℝ → ℝ) : pull q (divide q f) = f := by
  funext D
  rw [pull,divide,ite_eq_left (exp_pos _),log_exp,show -(-2*D)/2 = D by ring,← mul_assoc,
      ← exp_add,show -q*D + q*D = 0 by ring,exp_zero,one_mul]

theorem Poly.ladder (hp : Poly p) (q : ℤ) : DepthPoly q (pull q p) := by
  induction hp with
  | basic a m =>
    convert DepthPoly.basic (q := q) a m using 1
    funext D
    rw [pull,← exp_nat_mul,mul_left_comm,← exp_add]
    ring_nf
  | add _ _ ih ik =>
    convert ih.add ik using 1
    funext D
    simp only [pull,Pi.add_apply,mul_add]

/-- Conjugation of depth differentiation by the change of variable. -/
def step (q : ℝ) (p : ℝ → ℝ) (y : ℝ) := -q * p y - 2 * y * deriv p y

theorem step_smooth (q : ℝ) (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (step q p) :=
  (contDiff_const.mul hp).sub ((contDiff_const.mul contDiff_id).mul
    (contDiff_infty_iff_deriv.mp hp).2)

theorem deriv_pull (q : ℝ) (hp : ContDiff ℝ ∞ p) :
    deriv (pull q p) = pull q (step q p) := by
  funext D
  have hd := (hp.differentiable (by simp) (exp (-2*D))).hasDerivAt
  have he := (((hasDerivAt_id' D).const_mul (-q)).exp).fun_mul
    (hd.comp D ((hasDerivAt_id' D).const_mul (-2:ℝ)).exp)
  apply (he.congr_deriv ?_).deriv
  simp only [pull,step,Function.comp_apply]
  ring

theorem deriv_step (q : ℝ) (hp : ContDiff ℝ ∞ p) (y : ℝ) :
    deriv (step q p) y = step (q+2) (deriv p) y := by
  obtain ⟨hd,hs⟩ := contDiff_infty_iff_deriv.mp hp
  have hd' := (hs.differentiable (by simp) y).hasDerivAt
  have he := ((hd y).hasDerivAt.const_mul (-q)).fun_sub
    (((hasDerivAt_id' y).const_mul 2).fun_mul hd')
  apply (he.congr_deriv ?_).deriv
  unfold step
  ring

theorem step_bound (hq : 0 ≤ q) (hy : y ∈ Icc (0:ℝ) 1)
    (h₀ : |p y| ≤ δ) (h₁ : |deriv p y| ≤ δ) :
    |step q p y| ≤ (q+2) * δ := by
  have hδ := (abs_nonneg _).trans h₀
  have hy' : 0 ≤ 2*y := mul_nonneg (by norm_num) hy.1
  unfold step
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg hq,abs_mul,abs_of_nonneg hy',add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ hq)
    (mul_le_mul (by linarith [hy.2] : 2*y ≤ 2) h₁ (abs_nonneg _) (by norm_num))

theorem pull_bound (hq : 0 ≤ q) (hD : 0 ≤ D) (p : ℝ → ℝ) :
    |pull q p D| ≤ |p (exp (-2*D))| := by
  rw [pull,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hD))

theorem pull_jets (hq : 0 ≤ q) (hp : ContDiff ℝ ∞ p) (hδ : 0 < δ)
    (h : ∀ y ∈ Icc (0:ℝ) 1, |p y| ≤ δ ∧ |deriv p y| ≤ δ ∧ |deriv (deriv p) y| ≤ δ)
    (hD : 0 ≤ D) :
    |pull q p D| ≤ (q+4)^2 * δ ∧ |deriv (pull q p) D| ≤ (q+4)^2 * δ ∧
      |deriv (deriv (pull q p)) D| ≤ (q+4)^2 * δ := by
  let y := exp (-2*D)
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  obtain ⟨h₀,h₁,h₂⟩ := h y hy
  have hb : |step q p y| ≤ (q+4)*δ :=
    (step_bound hq hy h₀ h₁).trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
  have hc : |deriv (step q p) y| ≤ (q+4)*δ := by
    rw [deriv_step q hp,show q+4 = (q+2)+2 by ring]
    exact step_bound (by linarith) hy h₁ h₂
  rw [deriv_pull q hp,deriv_pull q (step_smooth q hp)]
  refine ⟨(pull_bound hq hD p).trans (h₀.trans ?_),
    (pull_bound hq hD _).trans (hb.trans ?_),
    (pull_bound hq hD _).trans ((step_bound hq hy hb hc).trans ?_)⟩
  · exact le_mul_of_one_le_left hδ.le (by nlinarith)
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ.le

end UnitDepth
open UnitDepth

/-- For any allowed positive first exponent, the depth ladder approximates
a smooth target with a zero tail. All three estimates hold out to infinity. -/
theorem depth_approx {q : ℤ} (hq : 0 < q) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : ∀ D ≥ R, f D = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, DepthPoly q g ∧ ∀ D ≥ 0, |f D - g D| ≤ ε ∧ |deriv f D - deriv g D| ≤ ε ∧
      |deriv (deriv f) D - deriv (deriv g) D| ≤ ε := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let δ := ε / ((q:ℝ)+4)^2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : ((q:ℝ)+4)^2 * δ = ε := mul_div_cancel₀ _ (by positivity)
  have hs := divide_smooth q hf hR
  obtain ⟨p,hp,_,_,hb⟩ := two_jets hs hd
  let g := pull q p
  have hg : DepthPoly q g := hp.ladder q
  have he : pull q (divide q f - p) = f - g := by
    funext D
    have h := congrFun (pull_divide q f) D
    simp only [g,pull,Pi.sub_apply,mul_sub] at h ⊢
    rw [h]
  have hdg : deriv (f - g) = deriv f - deriv g := funext fun t =>
    (((hf.differentiable (by simp) t).hasDerivAt).sub
      (hg.smooth.differentiable (by simp) t).hasDerivAt).deriv
  have hddg : deriv (deriv f - deriv g) = deriv (deriv f) - deriv (deriv g) :=
    funext fun t => (((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t).hasDerivAt.sub
      ((contDiff_infty_iff_deriv.mp hg.smooth).2.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨g,hg,fun D hD => ?_⟩
  have ht := pull_jets (p := divide q f - p) hq'.le (hs.sub hp.smooth) hd hb hD
  rw [hd',he,hdg,hddg] at ht
  exact ht

end SingleControl.WavePacket
