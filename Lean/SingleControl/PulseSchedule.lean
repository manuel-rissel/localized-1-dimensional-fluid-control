module

public import SingleControl.PulseFixedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preceding intervals on the ordinary train
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

open ListData

variable {T x h : ℝ} {n m : ℕ}

def lag (m : ℕ) : ℝ := 1 / (2 * ((m:ℝ)+1))

theorem lag_pos (m : ℕ) : 0 < lag m := by
  unfold lag
  positivity

theorem lag_le (m : ℕ) : lag m ≤ 1 := by
  unfold lag
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem lag_eq (m : ℕ) (h : ℝ) : lag m*h = spacing m h / 2 := by
  unfold lag spacing
  field_simp

theorem scheduled (d : ListData m) (hh : 0 < h) (hf : d.Fine h) (hx : 0 ≤ x)
    (he : x + n * h ≤ T) :
    History.Started Finset.univ (begins (d.slots (n := n) x h hh))
      (ends (d.slots (n := n) x h hh)) (lag m) h T := by
  refine ⟨lag_pos _,hh,?_,?_,?_,?_⟩
  · intro i _
    rw [lag_eq]
    unfold begins
    linarith [(d.endpoints x hh hf i).1]
  · intro i _
    have hsp : 0 ≤ spacing m h := by unfold spacing; positivity
    unfold begins
    linarith [(d.endpoints x hh hf i).2,sq_nonneg (d.slots x h hh i).r]
  · intro i _
    exact sub_le_self _ (sq_nonneg _)
  · intro i _ j _ h
    rw [lag_eq]
    rcases lt_or_gt_of_ne (show label i ≠ label j from fun he => h (label_injective he))
      with h|h
    · exact Or.inl (d.ordering x hh hf h)
    · exact Or.inr (d.ordering x hh hf h)

end SingleControl.Pulse.Cartesian
