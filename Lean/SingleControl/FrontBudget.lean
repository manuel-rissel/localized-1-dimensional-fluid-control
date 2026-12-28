module
public import SingleControl.FrontWindows
public import Boundary.PathComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Drift and diffusion margins for the passive comparison theorem -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

theorem margins {θ : ℝ} (hθ : 0 < θ) (R L D : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ κ : ℝ, 0 < κ → κ ≤ σ^4 →
      let c := Real.exp (-((3+L)*1))/2
      R*σ^2 ≤ c*(θ*σ) ∧ 2*κ ≤ (c*(θ*σ))^2 ∧ D*κ ≤ 3/4*(c*(θ*σ))^2 := by
  let c := Real.exp (-((3+L)*1))/2
  have hc : 0 < c := by unfold c; positivity
  have h : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := h.const_mul R
  have h₂ := (h.pow 2).const_mul 2
  have h₃ := (h.pow 2).const_mul |D|
  simp only [mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h₁ h₂ h₃
  filter_upwards [self_mem_nhdsWithin,h₁.eventually (gt_mem_nhds (mul_pos hc hθ)),
    h₂.eventually (gt_mem_nhds (sq_pos_of_pos (mul_pos hc hθ))),
    h₃.eventually (gt_mem_nhds (show 0 < 3/4*(c*θ)^2 by positivity))]
    with σ hσ hs hu hv
  intro κ hκ hk
  have hp : 0 < σ := hσ
  change R * σ^2 ≤ c*(θ*σ) ∧ 2*κ ≤ (c*(θ*σ))^2 ∧ D*κ ≤ 3/4*(c*(θ*σ))^2
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hs.le hp.le],
    by linarith only [hk,mul_le_mul_of_nonneg_right hu.le (sq_nonneg σ)],
    by linarith only [mul_le_mul (le_abs_self D) hk hκ.le (abs_nonneg D),
      mul_le_mul_of_nonneg_right hv.le (sq_nonneg σ)]⟩

theorem decay_small (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 2*M * Real.exp (-D) ≤ ε := by
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).const_mul (2*M)
  rw [mul_zero] at h
  obtain ⟨D,hd⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨D,le_of_lt hd⟩

end SingleControl.Reversal
