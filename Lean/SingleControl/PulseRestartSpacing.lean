module
public import SingleControl.PulseHistory
public import SingleControl.PulseLedgerFlux
public import SingleControl.PulseLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reserving slots and a preceding gap from separation of end times -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open scoped Topology

variable {ι : Type} [Fintype ι] {p : ι → Slot} {h c B T : ℝ}

/-- The same gap fraction works on the entire tail of meshes. -/
def gap (c : ℝ) := min 1 (c / 2)

theorem gap_mem (hc : 0 < c) : gap c ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min one_pos (half_pos hc), min_le_left _ _⟩

theorem room {s : Slot} (hh : 0 < h) (hsmall : B^2 * h ≤ c / 2)
    (hr : s.r ≤ B * h) : s.r^2 + gap c * h ≤ c * h := by
  calc
    _ ≤ (B*h)^2 + c / 2 * h := add_le_add (pow_le_pow_left₀ s.pos.le hr 2)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    _ = (B^2 * h) * h + c / 2 * h := by ring
    _ ≤ (c / 2) * h + c / 2 * h :=
      add_le_add (mul_le_mul_of_nonneg_right hsmall hh.le) le_rfl
    _ = _ := by ring

theorem inside_cell {s : Slot} {a : ℝ} (hh : 0 < h) (hsmall : B^2 * h ≤ c / 2)
    (hr : s.r ≤ B * h) (he : a + c*h ≤ s.stop) : a ≤ origin s (gap c*h) := by
  unfold origin
  linarith [room hh hsmall hr]

theorem reserve (hc : 0 < c) (hh : 0 < h) (hsmall : B^2 * h ≤ c / 2)
    (hr : ∀ i, (p i).r ≤ B*h) (h₀ : ∀ i, c*h ≤ (p i).stop)
    (hT : ∀ i, (p i).stop < T)
    (hd : ∀ i j, i ≠ j → c*h ≤ |(p i).stop - (p j).stop|) :
    Packed T T p ∧ History.Started Finset.univ (begins p) (ends p) (gap c) h T := by
  have hg := mul_pos (gap_mem hc).1 hh
  have hf (i) : 0 ≤ begins p i - gap c*h :=
    inside_cell hh hsmall (hr i) (by rw [zero_add]; exact h₀ i)
  have he (i) : 0 ≤ (p i).stop - (p i).r^2 := hg.le.trans (sub_nonneg.mp (hf i))
  have hm (i j) (hn : i ≠ j) :
      ends p i + gap c*h ≤ begins p j ∨ ends p j + gap c*h ≤ begins p i := by
    unfold ends begins
    rcases le_abs.mp (hd i j hn) with h|h
    · right; linarith [room hh hsmall (hr i)]
    · left; linarith [room hh hsmall (hr j)]
  refine ⟨⟨he,?_,?_⟩,⟨(gap_mem hc).1,hh,fun i _ => hf i,?_,?_,fun i _ j _ => hm i j⟩⟩
  · intro i t ht
    rw [sub_self]
    exact ⟨(he i).trans_lt ht.1,ht.2.trans (hT i)⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro t hi hj
    change begins p i < t ∧ t < ends p i at hi
    change begins p j < t ∧ t < ends p j at hj
    rcases hm i j hij with h|h <;> linarith
  · exact fun i _ => (sub_le_self _ (sq_nonneg _)).trans (hT i).le
  · exact fun i _ => sub_le_self _ (sq_nonneg _)

theorem reserve_eventually {I : ℕ → Type} [∀ n, Fintype (I n)] {h : ℕ → ℝ}
    {q : ∀ n, I n → Slot} (hc : 0 < c) (hh : ∀ n, 0 < h n)
    (hl : Tendsto h atTop (𝓝 0))
    (hr : ∀ n i, (q n i).r ≤ B*h n) (h₀ : ∀ n i, c*h n ≤ (q n i).stop)
    (hT : ∀ n i, (q n i).stop < T)
    (hd : ∀ n i j, i ≠ j → c*h n ≤ |(q n i).stop - (q n j).stop|) :
    ∀ᶠ n in atTop, Packed T T (q n) ∧
      History.Started Finset.univ (begins (q n)) (ends (q n)) (gap c) (h n) T := by
  have hs : Tendsto (fun n => B^2 * h n) atTop (𝓝 0) := by
    simpa using hl.const_mul (B^2)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hc))] with n hn
  exact reserve hc (hh n) (le_of_lt hn) (hr n) (h₀ n) (hT n) (hd n)

end SingleControl.PulseRestart
