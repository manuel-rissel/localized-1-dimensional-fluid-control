module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering two angular derivatives after discarding a constant mode -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open Set Function
open scoped ContDiff

variable {f : ℝ → ℝ} {T : ℝ}

theorem periodic_deriv (hp : Periodic f T) : Periodic (deriv f) T := by
  intro x
  have h : (fun u => f (u + T)) = f := funext hp
  rw [← deriv_comp_add_const, h]

theorem periodic_oscillation (hT : 0 < T) (hf : Differentiable ℝ f) (hp : Periodic f T)
    {B : ℝ} (hb : ∀ u, |deriv f u| ≤ B) (x y : ℝ) :
    |f x - f y| ≤ B * T := by
  obtain ⟨a,ha,hxa⟩ := hp.exists_mem_Ico hT x y
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => hf u) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
    (mem_univ y) (mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.1)] at h
  rw [hxa]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ha.2]) ((abs_nonneg _).trans (hb y)))

/-- A constant error in the second derivative is pinned down by periodicity.
The undifferentiated error is measured relative to an arbitrary basepoint. -/
theorem periodic_jet_bounds (hT : 0 < T) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hp : Periodic f T)
    {c δ : ℝ} (hb : ∀ x, |deriv (deriv f) x - c| ≤ δ) (x y : ℝ) :
    |f x - f y| ≤ (2*δ)*T*T ∧ |deriv f x| ≤ (2*δ)*T ∧ |deriv (deriv f) x| ≤ 2*δ := by
  have hp' := periodic_deriv hp
  obtain ⟨a,_,ha⟩ := exists_deriv_eq_zero hT hf.continuous.continuousOn hp.eq.symm
  obtain ⟨b,_,hb'⟩ := exists_deriv_eq_zero hT hd.continuous.continuousOn hp'.eq.symm
  have h₂ (u : ℝ) : |deriv (deriv f) u| ≤ 2*δ := by
    have hc := hb b
    rw [hb',zero_sub,abs_neg] at hc
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hc,abs_le.mp (hb u)]
  have h₁ (u : ℝ) : |deriv f u| ≤ (2*δ)*T := by
    simpa only [ha,sub_zero] using periodic_oscillation hT hd hp' h₂ u a
  exact ⟨periodic_oscillation hT hf hp h₁ x y,h₁ x,h₂ x⟩

theorem periodic_estimate (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2 * Real.pi))
    (h0 : f 0 = 0) {c δ : ℝ} (he : 0 < δ) (hb : ∀ x, |deriv (deriv f) x - c| ≤ δ)
    (x : ℝ) :
    |f x| ≤ (2 * Real.pi + 1)^2 * (2*δ) ∧
    |deriv f x| ≤ (2 * Real.pi + 1)^2 * (2*δ) ∧
    |deriv (deriv f) x| ≤ (2 * Real.pi + 1)^2 * (2*δ) := by
  let T := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  have hδ : 0 ≤ 2 * δ := (mul_pos two_pos he).le
  obtain ⟨hd,hf'⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨h,h₁,h₂⟩ := periodic_jet_bounds hT hd (contDiff_infty_iff_deriv.mp hf').1 hp hb x 0
  rw [h0,sub_zero] at h
  refine ⟨h.trans ?_,h₁.trans ?_,h₂.trans ?_⟩
  · rw [mul_assoc,mul_comm (2*δ)]
    exact mul_le_mul_of_nonneg_right (show T*T ≤ (T+1)^2 by nlinarith) hδ
  · rw [mul_comm (2*δ)]
    exact mul_le_mul_of_nonneg_right (show T ≤ (T+1)^2 by nlinarith) hδ
  · exact le_mul_of_one_le_left hδ (show 1 ≤ (T+1)^2 by nlinarith)

end SingleControl.WavePacket
