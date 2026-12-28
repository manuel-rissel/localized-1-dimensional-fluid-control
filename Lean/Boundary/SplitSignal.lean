module

public import Boundary.Program
public import Boundary.DriftPullback

/-!
# Separating the two parts of the second control

In fast time the incoming signal is bounded independently of compression.
The reversal contributes a fixed pulse multiplied by the inverse compression
scale. Both signals are smooth across all cycle boundaries.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set
open scoped ContDiff

def incoming (a : Plane → ℝ) (S : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  stitch S S 1 n (fun j z => a (j*(S/n),displacement Profiles.ρ z)) s

def outgoing (S : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  stitch S S 1 n (fun _ z => 3 * Profiles.ρ (z-1) / 4) s

variable {a : Plane → ℝ} {S b δ : ℝ} {n : ℕ} {α β : ℝ → ℝ}

theorem incoming_smooth (ha : ContDiff ℝ ∞ a) (S : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (incoming a S n) :=
  stitch_smooth S S 1 n fun _ =>
    ha.comp (contDiff_const.prodMk (displacement_smooth Profiles.ρ_smooth))

theorem outgoing_smooth (S : ℝ) (n : ℕ) : ContDiff ℝ ∞ (outgoing S n) :=
  stitch_smooth S S 1 n fun _ =>
    (contDiff_const.mul (Profiles.ρ_smooth.comp (contDiff_id.sub contDiff_const))).div_const _

private theorem incoming_off (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (u z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) : a (u,displacement Profiles.ρ z) = 0 := by
  by_contra h
  have hm := inflow_support Profiles.ρ_smooth Profiles.ρ_support.subset Profiles.ρ_mass ha u
    (subset_tsupport (fun y => a (u,displacement Profiles.ρ y)) h)
  exact hz.elim (not_le_of_gt hm.1) (not_le_of_gt hm.2)

theorem pulse_off (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) : Profiles.ρ z = 0 := by
  by_contra h
  have hm := Profiles.ρ_support.subset h
  exact hz.elim (not_le_of_gt hm.1) (not_le_of_gt hm.2)

private theorem clock_start (S : ℝ) (n j : ℕ) : cycleClock S S 1 n j 0 ≤ 0 := by
  simp [cycleClock]

theorem incoming_zero (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) (n : ℕ) :
    incoming a S n 0 = 0 := by
  unfold incoming stitch
  apply Finset.sum_eq_zero
  intro j _
  exact incoming_off ha _ _ (.inl (clock_start S n j))

theorem outgoing_zero (S : ℝ) (n : ℕ) : outgoing S n 0 = 0 := by
  unfold outgoing stitch
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [pulse_off _ (.inl (by linarith [clock_start S n j])),mul_zero,zero_div]

/-- Every fast time lies on a closed cycle. At the right endpoint we
use the last cycle instead of the integer part of the normalized time. -/
theorem cover_cycles (hS : 0 < S) (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∃ j < n, ∃ z ∈ Icc (0:ℝ) 3, cycleTime S S 1 n j z = t := by
  let r := t / (S/n)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : 0 ≤ r := div_nonneg ht.1 (div_pos hS hp).le
  have h₁ : r ≤ n := by
    apply (div_le_iff₀ (div_pos hS hp)).mpr
    rw [mul_div_cancel₀ _ hp.ne']
    exact ht.2
  obtain ⟨j,hj,hlo,hhi⟩ : ∃ j < n, (j:ℝ) ≤ r ∧ r ≤ j + 1 := by
    rcases h₁.eq_or_lt with he | hl
    · refine ⟨n-1,Nat.sub_lt hn Nat.one_pos,?_⟩
      rw [Nat.cast_sub hn,Nat.cast_one,he]
      constructor <;> linarith
    · exact ⟨⌊r⌋₊,(Nat.floor_lt h₀).mpr hl,Nat.floor_le h₀,(Nat.lt_floor_add_one r).le⟩
  refine ⟨j,hj,cycleClock S S 1 n j t,?_,cycleTime_clock hS one_pos hn _ _ _⟩
  simp only [cycleClock,one_mul,sub_self,sub_zero]
  change 3 * (r - j) ∈ Icc (0:ℝ) 3
  constructor <;> linarith

theorem incoming_cycle (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hS : 0 < S) {j : ℕ} (hj : j < n) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 3) :
    incoming a S n (cycleTime S S 1 n j z) = a (j*(S/n),displacement Profiles.ρ z) := by
  unfold incoming
  refine stitch_cycle hS one_pos S ?_ hj hz
  intro i
  exact ((subset_tsupport _).trans
    (inflow_support Profiles.ρ_smooth Profiles.ρ_support.subset Profiles.ρ_mass ha _)).trans
    (Ioo_subset_Ioo_right (by norm_num : (1:ℝ) ≤ 3))

theorem outgoing_cycle (hS : 0 < S) {j : ℕ} (hj : j < n)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 3) :
    outgoing S n (cycleTime S S 1 n j z) = 3 * Profiles.ρ (z-1) / 4 := by
  unfold outgoing
  refine stitch_cycle hS one_pos S ?_ hj hz
  intro i t ht
  have hm : Profiles.ρ (t-1) ≠ 0 := by
    intro he
    apply ht
    simp [he]
  obtain ⟨hlo,hhi⟩ := Profiles.ρ_support.subset hm
  constructor <;> linarith

/-- The second signal splits into a regular inflow and a large reversal.
The equality holds at switching times as well as inside each pulse. -/
theorem IsSchedule.split_signal (h : IsSchedule Profiles.ρ a S b δ n α β)
    (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hS : 0 < S) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    β (fastTime b S δ t) = incoming a S n t - δ⁻¹ * outgoing S n t := by
  obtain ⟨j,hj,z,hz,rfl⟩ := cover_cycles hS h.cycles_pos ht
  have he : fastTime b S δ (cycleTime S S 1 n j z) = cycleTime S b δ n j z := by
    unfold fastTime cycleTime
    ring
  rw [he,incoming_cycle ha hS hj hz,outgoing_cycle hS hj hz]
  by_cases h₁ : z ≤ 1
  · rw [(h.inflow j hj z ⟨hz.1,h₁⟩).2,pulse_off _ (.inl (sub_nonpos.mpr h₁))]
    ring
  rw [incoming_off ha _ z (.inr (le_of_not_ge h₁))]
  by_cases h₂ : z ≤ 2
  · have hb := (h.reversal j hj (z-1) ⟨by linarith,by linarith⟩).2
    rw [add_sub_cancel] at hb
    rw [hb]
    field_simp
    ring
  have hb := (h.outflow j hj (z-2) ⟨by linarith,by linarith [hz.2]⟩).2
  rw [add_sub_cancel] at hb
  rw [hb,pulse_off _ (.inr (by linarith))]
  ring

end LocalizedBoundary
