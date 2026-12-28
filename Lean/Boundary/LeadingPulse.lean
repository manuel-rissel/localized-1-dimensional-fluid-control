module

public import Boundary.SplitSignal

/-!
# The first control in fast time

The change of time removes the compression factor from the first control.
The resulting pulse is the same in each cycle. The regular incoming part
of the second control stays bounded on a closed ball of parameters.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set Metric
open scoped ContDiff

def leading (S : ℝ) (n : ℕ) : ℝ → ℝ :=
  stitch S S 1 n (fun _ z => (15 * Profiles.ρ z - 3 * Profiles.ρ (z-2)) / 4)

theorem leading_smooth (S : ℝ) (n : ℕ) : ContDiff ℝ ∞ (leading S n) :=
  stitch_smooth S S 1 n fun _ =>
    ((contDiff_const.mul Profiles.ρ_smooth).sub
      (contDiff_const.mul (Profiles.ρ_smooth.comp (contDiff_id.sub contDiff_const)))).div_const _

theorem leading_cycle {S : ℝ} {n : ℕ} (hS : 0 < S) {j : ℕ} (hj : j < n)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 3) :
    leading S n (cycleTime S S 1 n j z) = (15 * Profiles.ρ z - 3 * Profiles.ρ (z-2)) / 4 := by
  unfold leading
  refine stitch_cycle hS one_pos S ?_ hj hz
  intro i t ht
  constructor
  · by_contra! h
    apply ht
    simp [pulse_off t (.inl h), pulse_off (t-2) (.inl (by linarith))]
  · by_contra! h
    apply ht
    simp [pulse_off t (.inr (by linarith)), pulse_off (t-2) (.inr (by linarith))]

theorem IsSchedule.leading_signal {a : Plane → ℝ} {S b δ : ℝ} {n : ℕ} {α β : ℝ → ℝ}
    (h : IsSchedule Profiles.ρ a S b δ n α β)
    (hS : 0 < S) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc 0 S) :
    δ * α (fastTime b S δ t) = leading S n t := by
  obtain ⟨j,hj,z,hz,rfl⟩ := cover_cycles hS h.cycles_pos ht
  have he : fastTime b S δ (cycleTime S S 1 n j z) = cycleTime S b δ n j z := by
    unfold fastTime cycleTime
    ring
  rw [he,leading_cycle hS hj hz]
  by_cases h₁ : z ≤ 1
  · rw [(h.inflow j hj z ⟨hz.1,h₁⟩).1,pulse_off (z-2) (.inl (by linarith))]
    field_simp
    ring
  rw [pulse_off z (.inr (le_of_not_ge h₁))]
  by_cases h₂ : z ≤ 2
  · have hr := (h.reversal j hj (z-1) ⟨by linarith,by linarith⟩).1
    rw [add_sub_cancel] at hr
    rw [hr,pulse_off (z-2) (.inl (sub_nonpos.mpr h₂))]
    ring
  have ho := (h.outflow j hj (z-2) ⟨by linarith,by linarith [hz.2]⟩).1
  rw [add_sub_cancel] at ho
  rw [ho]
  field_simp
  ring

/-- The incoming amplitude is bounded before multiplication by any spatial lift. -/
theorem incoming_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E →ᵃ[ℝ] (Plane → ℝ)} {S : ℝ}
    (hc : Continuous (fun p : E × Plane => a p.1 p.2))
    (hs : ∀ p, tsupport (a p) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) (n : ℕ) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ closedBall (0 : E) r, ∀ t, |incoming (a p) S n t| ≤ B := by
  let K : Set Plane := Icc 0 S ×ˢ Icc (1/2) (3/4)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : E) r).prod hk).exists_bound_of_continuousOn
    hc.continuousOn
  have hB : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨n * max C 0, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro p hp t
  have ha (z : Plane) : |a p z| ≤ max C 0 := by
    by_cases hz : a p z = 0
    · rwa [hz,abs_zero]
    have hm : z ∈ K :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hs p (subset_tsupport _ hz))
    rw [← Real.norm_eq_abs]
    exact (hC (p,z) ⟨hp,hm⟩).trans (le_max_left _ _)
  unfold incoming stitch
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ _ => ha _)).trans_eq (by simp))

end LocalizedBoundary
