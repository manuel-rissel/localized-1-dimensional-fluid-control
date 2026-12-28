module
public import SingleControl.LastCutGap
public import SingleControl.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support and primitive of the physical normal signal -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable {T Δ t : ℝ}

theorem signal_control (L : ℝ) (hδ : 0 < δ) (ha : T-Δ < b-δ) (hb : b < T) :
    Control T Δ (signal L b δ) := by
  have h := signal_support L b hδ
  rw [mul_one] at h
  exact ⟨signal_smooth _ _ _,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans (Icc_subset_Ioo ha hb)⟩

theorem signal_before (L : ℝ) (hδ : 0 < δ) (hb : δ ≤ b) (ht : t ≤ b-δ) :
    Pulse.primitive (signal L b δ) t = 0 := by
  have h := signal_support L b hδ
  rw [mul_one] at h
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  exact fun s hs => zero_before (signal_smooth L b δ).continuous h _ (hs.2.trans
    (max_le (sub_nonneg.mpr hb) ht))

theorem signal_after (L : ℝ) (hδ : 0 < δ) (hb : δ ≤ b) (ht : b ≤ t) :
    Pulse.primitive (signal L b δ) t = -L := by
  have h := signal_support L b hδ
  have hi := interior_maximal ((subset_tsupport _).trans h) (signal_smooth _ _ _).continuous.isOpen_support
  rw [interior_Icc] at hi
  have h₀ := signal_before L hδ hb le_rfl
  have h₁ := signal_integral L b hδ
  rw [mul_one] at h₁
  have h₂ : (∫ s in b..t, signal L b δ s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ht]
    exact fun _ hs => Function.notMem_support.mp fun hn => (hi hn).2.not_ge hs.1
  have hc := (signal_smooth L b δ).continuous
  rw [Pulse.primitive,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b t),h₂,add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (b-δ)) (hc.intervalIntegrable (b-δ) b),h₁]
  rw [Pulse.primitive] at h₀
  rw [h₀,zero_add]

theorem signal_primitive (hL : 0 ≤ L) (hδ : 0 < δ) (hb : δ ≤ b) (t : ℝ) :
    Pulse.primitive (signal L b δ) t ∈ Icc (-L) 0 := by
  have hc := (signal_smooth L b δ).continuous
  have hm : Antitone (Pulse.primitive (signal L b δ)) := by
    intro a b' ha
    rw [Pulse.primitive,Pulse.primitive,← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b')]
    refine add_le_of_nonpos_right ?_
    rw [intervalIntegral.integral_of_le ha]
    exact integral_nonpos fun s => signal_nonpos hL hδ _ s
  constructor
  · rcases le_total t b with h|h
    · exact (signal_after L hδ hb le_rfl).symm.le.trans (hm h)
    exact (signal_after L hδ hb h).symm.le
  rcases le_total t (b-δ) with h|h
  · exact (signal_before L hδ hb h).le
  exact (hm h).trans (signal_before L hδ hb le_rfl).le

end SingleControl.Cut
