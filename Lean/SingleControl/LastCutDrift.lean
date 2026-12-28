module
public import SingleControl.LastCutBulk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform integrated error of the actual drift -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B C : ℝ}

def tail (ν b δ : ℝ) (F : ℝ → H Ω) := ν⁻¹ * ∫ t in b-δ*1..b, ‖F t‖^2

theorem drift_uniform (l : TraceLifts w) (hν : 0 < ν) (B : ℝ) :
    ∃ C : ℝ, ∀ {L b δ : ℝ} {F : ℝ → H Ω} {x : X Ω} {D : Drift Ω}
        {z : ℝ → Scalar Ω} {G : ℝ → H Ω} (s : Segment l ν L b δ F x),
      s.graphBound → 0 < δ → δ ≤ 1 → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      Multiplier s D → WeakDirichlet ν b 1 δ F D z G → z 0 = curl Ω x →
      ‖curl Ω x‖^2 + tail ν b δ F ≤ B →
      Tracks D (-(Pulse.firstFlow w).Z) L δ C := by
  obtain ⟨K,_,hm⟩ := w.mean.dom.curl_bound (S := 1)
  refine ⟨2*1 + K^2 * (ν⁻¹ * B),?_⟩
  intro L b δ F x D z G s hg hδ hδ' hb hf hd hz hi hB
  have hforce := fastTime_memLp hδ zero_le_one hb le_rfl hf
  have hbulk := (hz.parabolic hforce).energy.estimate hν hδ hb le_rfl hf
    (right_mem_Icc.mpr zero_le_one)
  rw [hi] at hbulk
  have hdiss : δ * (∫ t in (0:ℝ)..1, ‖G t‖^2) ≤ ν⁻¹ * B := by
    apply le_of_mul_le_mul_left _ hν
    rw [← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne', one_mul, ← mul_assoc, mul_comm ν δ]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbulk.trans hB)
  have hu := hm _ G hz.dissipation hz.gradient
  refine ⟨_,bulk_near s hg hν hδ hb hf hd hz hi hu,?_⟩
  apply integrated_gradient (a := fun t => K * ‖G t‖) hδ.le hδ' zero_le_one
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hu.1.integrable (by norm_num))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mp hu.1)
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hdiss (sq_nonneg _)

end SingleControl.Cut
