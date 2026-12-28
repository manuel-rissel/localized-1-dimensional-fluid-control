module
public import SingleControl.ClockMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Only one cutoff occurs on each cell -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.positive (i : Fin n) : 0 < ρ := (σ i).pos.trans_eq (m.radius i)

theorem Timing.inside_box (i : Fin n) : box ρ (σ i).stop ⊆ Ioo a b := by
  intro t ht
  have h := m.span i
  exact ⟨by linarith [h.1,m.small,ht.1,sq_nonneg ρ],
    by linarith [h.2,m.small,ht.2,sq_nonneg ρ]⟩

theorem Timing.single {t : ℝ} (hi : t ∈ Icc ((σ i).stop-h/2) ((σ i).stop+h/2))
    (hj : j ≠ i) : t ∉ box ρ (σ j).stop := by
  intro ht
  rcases lt_or_gt_of_ne hj with h'|h'
  · linarith [m.spacing h',hi.1,ht.2,m.small,sq_nonneg ρ]
  linarith [m.spacing h',hi.2,ht.1,m.small,sq_nonneg ρ]

theorem Timing.single_mask {t : ℝ} (hi : t ∈ Icc ((σ i).stop-h/2) ((σ i).stop+h/2)) :
    mask ρ σ =ᶠ[𝓝 t] fun r => 1-cut ρ (σ i).stop r := by
  have he : ∀ᶠ r in 𝓝 t, ∀ j : Fin n, j ≠ i → cut ρ (σ j).stop r = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ hn => (hn hj).elim)
    have ho := notMem_tsupport_iff_eventuallyEq.mp
      (show t ∉ tsupport (cut ρ (σ j).stop) from
        fun h => m.single hi hj (cut_support (m.positive j) _ h))
    exact ho.mono fun _ h _ => h
  filter_upwards [he] with r hr
  rw [mask,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => hr j hj)]

end SingleControl.Clock
