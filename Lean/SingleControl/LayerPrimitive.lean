module
public import SingleControl.CubicGain
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The double primitive of the front profile -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter SingleControl.Pulse SingleControl.Cone.Transition
open scoped ContDiff Topology

def twice (β : ℝ → ℝ) := primitive (primitive β)

theorem primitive_cont {β : ℝ → ℝ} (h : Continuous β) : Continuous (primitive β) :=
  intervalIntegral.continuous_primitive h.intervalIntegrable 0

theorem primitive_smooth {β : ℝ → ℝ} (h : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (primitive β) := by
  have hd := primitive_deriv h.continuous
  rw [contDiff_infty_iff_deriv,show deriv (primitive β) = β from funext fun t => (hd t).deriv]
  exact ⟨fun t => (hd t).differentiableAt,h⟩

theorem primitive_left {β : ℝ → ℝ} (h : ∀ t ≤ 0, β t = 0) (t : ℝ) (ht : t ≤ 0) :
    primitive β t = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_symm]
  have h₀ : EqOn β (fun _ => (0:ℝ)) (uIcc t 0) := by
    rw [uIcc_of_le ht]
    exact fun x hx => h _ hx.2
  rw [intervalIntegral.integral_congr h₀]
  simp

theorem twice_moment {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    twice profile (P s) = moment s := by
  let G := fun r => twice profile (P r) + (P s - P r) * primitive profile (P r)
  have hd (r) (hr : r ∈ uIcc 0 s) :
      HasDerivAt G (ψ r ^ 2 * (P s - P r)) r := by
    rw [uIcc_of_le hs.1] at hr
    have hh : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans hs.2⟩
    have h := ((primitive_deriv (primitive_cont profile_continuous) _).comp r (P_deriv r)).add
      (((P_deriv r).const_sub (P s)).mul ((primitive_deriv profile_continuous _).comp r (P_deriv r)))
    apply h.congr_deriv
    rw [profile_eval hh,Function.comp_apply]
    ring
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((smooth.continuous.pow 2).mul (continuous_const.sub P_continuous)).intervalIntegrable 0 s)
  simpa [G,twice,moment,P_zero,primitive] using ht.symm

theorem primitive_error {β b : ℝ → ℝ} (h : Continuous β) (h' : Continuous b)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ t ∈ Icc (0:ℝ) 1, |β t - b t| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |primitive β x - primitive b x| ≤ ε := by
  unfold primitive
  rw [← intervalIntegral.integral_sub (h.intervalIntegrable _ _) (h'.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  apply le_trans _ (show ε * |x - 0| ≤ ε by
    rw [sub_zero,abs_of_nonneg hx.1]; exact mul_le_of_le_one_right hε hx.2)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hx.1]
  intro t ht
  rw [Real.norm_eq_abs]
  exact he t ⟨ht.1.le,ht.2.trans hx.2⟩

theorem smooth_profile {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ≤ 0, β t = 0) ∧
      (∀ t, |β t - profile t| ≤ ε) ∧
      ∀ s ∈ Icc (0:ℝ) 1, |twice β (P s) - moment s| ≤ ε := by
  obtain ⟨β,hβ,he,hs⟩ := profile_continuous.exists_contDiff_approx ⊤ continuous_const (fun _ => hε)
  have he' (x) : |β x - profile x| ≤ ε := by simpa [Real.dist_eq] using (he x).le
  refine ⟨β,hβ,fun t ht => Function.notMem_support.mp fun h =>
    hs h (profile_left ht),he',?_⟩
  intro s h
  rw [← twice_moment h]
  exact primitive_error (primitive_cont hβ.continuous) (primitive_cont profile_continuous) hε.le
    (primitive_error hβ.continuous profile_continuous hε.le (fun t _ => he' t))
    _ (forward ⟨s,h⟩).property

end SingleControl.Reversal
