module
public import SingleControl.IncomingVelocity
public import SingleControl.LastCutDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy cost of the incoming data in the forward passage -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

omit pa in
theorem old_bound (dom : Domain Ω Γ) (hν : 0 < ν) (B : ℝ) :
    ∃ C : ℝ, ∀ {b δ : ℝ} {F : ℝ → H Ω} {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω},
      0 < δ → δ ≤ 1 → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      WeakDirichlet ν b 1 δ F D z G →
      ‖z 0‖^2 + Cut.tail ν b δ F ≤ B →
      ∃ u : ℝ → ℝ, CurlBound dom 1 z u ∧
        ∀ s ∈ Icc (0:ℝ) 1, accumulated (fun t => δ*(1+u t)) s ≤ Real.sqrt δ * C := by
  obtain ⟨K,hK,hm⟩ := dom.curl_bound (S := 1)
  refine ⟨2*1 + K^2 * (ν⁻¹ * B),?_⟩
  intro b δ F D z G hδ hδ' hb hf hz hB
  have hforce := fastTime_memLp hδ zero_le_one hb le_rfl hf
  have hbulk := (hz.parabolic hforce).energy.estimate hν hδ hb le_rfl hf
    (right_mem_Icc.mpr zero_le_one)
  have hdiss : δ * (∫ t in (0:ℝ)..1, ‖G t‖^2) ≤ ν⁻¹ * B := by
    apply le_of_mul_le_mul_left _ hν
    rw [← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne', one_mul, ← mul_assoc, mul_comm ν δ]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbulk.trans hB)
  have hu := hm _ G hz.dissipation hz.gradient
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    (hu.1.integrable (by norm_num))
  refine ⟨_,hu,?_⟩
  intro s hs
  apply le_trans (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall fun _ => ?_) ((intervalIntegrable_const.add hi).const_mul δ))
  · apply integrated_gradient (a := fun t => K * ‖G t‖) hδ.le hδ' zero_le_one hi
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mp hu.1)
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hdiss (sq_nonneg _)
  · positivity

end SingleControl.Reversal
