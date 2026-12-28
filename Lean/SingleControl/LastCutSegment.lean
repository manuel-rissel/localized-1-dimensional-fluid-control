module
public import SingleControl.LastCutDrift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison in the drift of the nonlinear controlled segment -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B C : ℝ}

theorem segment_estimate (l : TraceLifts w) (hν : 0 < ν) (B : ℝ) :
    ∃ C : ℝ, ∀ {L b δ : ℝ} {F : ℝ → H Ω} {x : X Ω} (s : Segment l ν L b δ F x),
      s.graphBound → 0 < δ → δ ≤ 1 → 0 ≤ b-δ*1 → MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖curl Ω x‖^2 + tail ν b δ F ≤ B →
      FollowsCut (-(Pulse.firstFlow w).Z) L ν C δ (curl Ω x) (s.z b)
        (Real.sqrt (tail ν b δ F)) := by
  obtain ⟨C,hC⟩ := drift_uniform l hν B
  refine ⟨C,?_⟩
  intro L b δ F x s hg hδ hδ' hb hf hB
  have hforce := fastTime_memLp hδ zero_le_one hb le_rfl hf
  obtain ⟨G,hm,he⟩ := hg
  obtain ⟨M,hM,hE⟩ := l.motion_multiplier (signal_smooth L b δ).continuous
    (continuous_zero : Continuous (0 : ℝ → ℝ)) hm he
  obtain ⟨D,hD,hd⟩ := drift_pullback s hδ zero_lt_one M hM hE
  have sol := w.mean.dom.drift_solution hν zero_lt_one hδ F hforce D hD (hd.mono fun _ ht => ht.1)
  obtain ⟨z,Z,hz,h₀⟩ := sol (curl Ω x)
  obtain ⟨v,V,hv,h₁⟩ := sol 0
  have hmult : Multiplier s D := hd.mono fun _ ht => ht.2
  have hg : s.graphBound := ⟨G,hm,he⟩
  have ht := hC s hg hδ hδ' hb hf hmult hz h₀ hB
  have heq : s.z b = z 1 := by
    have heq := bulk_eq s hg hν hδ hb hf hmult hz h₀ 1 (right_mem_Icc.mpr zero_le_one)
    rwa [fastTime,sub_add_cancel] at heq
  have hv' : ‖v 1‖ ≤ Real.sqrt (tail ν b δ F) :=
    Real.le_sqrt_of_sq_le ((hv.parabolic hforce).energy.force_only h₁ hν hδ hb le_rfl hf
      (right_mem_Icc.mpr zero_le_one))
  intro q
  obtain ⟨u,W,hu,hi,h⟩ := WeakDirichlet.smooth_start w.mean.dom hz hv hforce hν hδ zero_lt_one h₁ q
  refine ⟨u,⟨D,ht,⟨W,hu⟩,hi⟩,?_⟩
  rw [heq]
  rw [h₀] at h
  calc
    _ = ‖(z 1 - v 1 - u 1) + v 1‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h hv')

theorem segment_exists (l : TraceLifts w) (hν : 0 < ν) (L : ℝ)
    (hδ : 0 < δ) (hb : δ ≤ b) (x : X Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    ∃ s : Segment l ν L b δ F x, s.graphBound := by
  obtain ⟨_,h⟩ := l.endpoints hν (mul_pos hδ zero_lt_one) (by rwa [mul_one]) x F hf
    (signal L b δ) (fun _ : Unit => 0) (signal_smooth _ _ _) (fun _ => contDiff_const)
    continuous_const (by simp; exact continuous_const)
  obtain ⟨s,hg,_⟩ := h ()
  exact ⟨s,hg⟩

end SingleControl.Cut
