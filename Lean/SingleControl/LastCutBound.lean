module
public import SingleControl.LastCutSegment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform strong last cut for the nonlinear effective equation -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z v : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B C : ℝ}

variable {Q : Set (Scalar Ω)}

/-- The comparison gives the full terminal vorticity error.
The incoming error appears with coefficient one. The ending time, body
force, initial value and endpoint representative can vary with δ. -/
theorem last_cut_bound (l : TraceLifts w) (hν : 0 < ν) (hL : 0 < L)
    (hB : 0 ≤ B) (hc : IsCompact Q) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {b : ℝ} {F : ℝ → H Ω} {x : X Ω} (s : Segment l ν L b δ F x),
      s.graphBound → δ ≤ b → MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖curl Ω x‖^2 + tail ν b δ F ≤ B → ∀ q ∈ Q,
      ‖s.z b - (last (outward w) w.mean.dom.isOpen L hL.le).operator w.mean.dom.isOpen q‖ <
        ‖curl Ω x-q‖ + Real.sqrt (tail ν b δ F) + ε := by
  obtain ⟨C,hC⟩ := segment_estimate l hν B
  have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 :=
    eventually_mem_nhdsWithin.and (h₀.eventually (ge_mem_nhds zero_lt_one))
  have hn : ∀ᶠ δ in 𝓝[>] 0, ∃ x y : Scalar Ω, ∃ d,
      FollowsCut (-(Pulse.firstFlow w).Z) L ν C δ x y d := by
    filter_upwards [hs] with δ h
    have hf : MemLp (0 : ℝ → H Ω) 2 (volume.restrict (Icc (0:ℝ) 1)) := MemLp.zero
    obtain ⟨s,hg⟩ := segment_exists l hν L h.1 h.2 0 hf
    exact ⟨_,_,_,hC s hg h.1 h.2 (by rw [mul_one]; exact sub_nonneg.mpr h.2) hf
      (by simpa [tail] using hB)⟩
  have hp := passive_compact (outward w) (reverse_smooth (Pulse.firstFlow w)) w.mean.dom
    (Pulse.firstFlow w).smooth.neg hL hν he hc hn
  filter_upwards [hp,hs] with δ hδ hs'
  intro b F x s hg hb hf hi q hq
  exact hδ q hq _ _ _ (hC s hg hs'.1 hs'.2 (by rw [mul_one]; exact sub_nonneg.mpr hb) hf hi)

end SingleControl.Cut
