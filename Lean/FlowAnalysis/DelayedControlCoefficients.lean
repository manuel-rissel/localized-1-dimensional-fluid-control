module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalActuatorCoefficients

@[expose] public section

/-!
# Delaying the same literal bounded measurable actuator coefficients

A zero-forcing interval is prepended by setting every coefficient to zero
up to the joining time and translating the original coefficient function
after that time. The finite exceptional set is translated and contains the
joining time. Global boundedness and strong measurability give L-infinity
on any prescribed finite control interval.

The resulting coefficients reconstruct exactly the correspondingly joined
physical force. No new coefficient selector or actuator is introduced.
-/

noncomputable section

namespace FlowAnalysis.DelayedControlCoefficients

open Set Filter MeasureTheory RealSmoothSobolev PhysicalControlWords
open PhysicalActuatorCoefficients
open scoped Topology

variable {N : ℕ}

def delay (τ : ℝ) (c : ℝ → Fin N → ℝ) : ℝ → Fin N → ℝ :=
  join τ (fun _ => 0) c

def switches (τ : ℝ) (A : Finset ℝ) : Finset ℝ := by
  classical
  exact insert τ (A.image (fun s => τ + s))

theorem delay_of_le (τ : ℝ) (c : ℝ → Fin N → ℝ) {t : ℝ} (ht : t ≤ τ) :
    delay τ c t = 0 := join_left τ _ _ ht

theorem delay_of_lt (τ : ℝ) (c : ℝ → Fin N → ℝ) {t : ℝ} (ht : τ < t) :
    delay τ c t = c (t - τ) := join_right τ _ _ ht

theorem ne_switch (τ : ℝ) (A : Finset ℝ) {t : ℝ} (ht : t ∉ switches τ A) :
    t ≠ τ := by
  intro h
  subst t
  exact ht (Finset.mem_insert_self _ _)

theorem shift_not_mem (τ : ℝ) (A : Finset ℝ) {t : ℝ}
    (ht : t ∉ switches τ A) : t - τ ∉ A := by
  intro h
  apply ht
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨t - τ, h, by ring⟩

/-- The original global bound suffices for every final time T. The old
duration S occurs only in the supplied admissibility certificate. -/
theorem admissible {S T τ : ℝ} {A : Finset ℝ} {c : ℝ → Fin N → ℝ}
    (hc : IsAdmissible S A c) : IsAdmissible T (switches τ A) (delay τ c) := by
  obtain ⟨hm, ⟨B, hB, hb⟩, hcont, _⟩ := hc
  have hm' : StronglyMeasurable (delay τ c) :=
    join_stronglyMeasurable τ (fun _ => 0) c stronglyMeasurable_const hm
  have hb' : ∀ t i, |delay τ c t i| ≤ B := by
    intro t i
    by_cases ht : t ≤ τ
    · rw [delay_of_le τ c ht]
      simpa only [Pi.zero_apply, abs_zero] using hB
    · rw [delay_of_lt τ c (lt_of_not_ge ht)]
      exact hb (t - τ) i
  refine ⟨hm', ⟨B, hB, hb'⟩, ?_, ?_⟩
  · intro t ht
    change ContinuousAt (join τ (fun _ => 0) c) t
    rcases lt_or_gt_of_ne (ne_switch τ A ht) with hlt | hgt
    · apply continuousAt_const.congr_of_eventuallyEq
      exact join_eventually_left τ (fun _ => 0) c hlt
    · have hh : ContinuousAt (fun s : ℝ => c (s - τ)) t :=
        (hcont (t - τ) (shift_not_mem τ A ht)).comp
          (f := fun s : ℝ => s - τ) (x := t)
          (continuousAt_id.sub continuousAt_const)
      apply hh.congr_of_eventuallyEq
      exact join_eventually_right τ (fun _ => 0) c hgt
  · intro i
    have hmi := (continuous_apply i).comp_stronglyMeasurable hm'
    apply memLp_top_of_bound hmi.aestronglyMeasurable B
    exact Eventually.of_forall (fun t => by
      simpa only [Real.norm_eq_abs] using hb' t i)

/-- The delayed coefficients synthesize the actual delayed physical force. -/
theorem delay_reconstruct (τ : ℝ) (g : Fin N → SmoothField)
    (wforce : ℝ → SmoothField) (c : ℝ → Fin N → ℝ)
    (hrec : ∀ t, wforce t = ∑ i, c t i • g i) (t : ℝ) :
    join τ (fun _ => 0) wforce t = ∑ i, delay τ c t i • g i := by
  by_cases ht : t ≤ τ
  · rw [join_left τ _ _ ht, delay_of_le τ c ht]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  · rw [join_right τ _ _ (lt_of_not_ge ht), delay_of_lt τ c (lt_of_not_ge ht)]
    exact hrec (t - τ)

end FlowAnalysis.DelayedControlCoefficients
