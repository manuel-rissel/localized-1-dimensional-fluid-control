module

public import Mathlib.Analysis.ODE.Gronwall

/-! # Stability under a uniform defect in the differential equation -/

@[expose] public section
namespace Planar.Linearised
open Set

/-- The amplification factor depends only on the length of the interval
and the linear growth coefficient. No completeness assumption is needed. -/
theorem defect_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s S C : ℝ} (hs : s ≤ S) (hc : 0 ≤ C) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ∀ u : ℝ → E, ContinuousOn u (Icc s S) → ‖u s‖ ≤ ε →
      (∀ t ∈ Ico s S, ∃ v, HasDerivWithinAt u v (Icc s S) t ∧ ‖v‖ ≤ ε + C * ‖u t‖) →
      ‖u S‖ ≤ M * ε := by
  refine ⟨gronwallBound 1 C 1 (S - s),?_⟩
  intro ε _ u hu h₀ h
  let d := fun t => derivWithin u (Ici t) t
  have hd (t : ℝ) (ht : t ∈ Ico s S) :
      HasDerivWithinAt u (d t) (Ici t) t ∧ ‖d t‖ ≤ C * ‖u t‖ + ε := by
    obtain ⟨v,hv,hb⟩ := h t ht
    have hr : HasDerivWithinAt u v (Ici t) t :=
      hv.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
        (Icc_subset_Icc ht.1 le_rfl))
    rw [show d t = v from hr.derivWithin (uniqueDiffWithinAt_Ici t),add_comm]
    exact ⟨hr,hb⟩
  refine (norm_le_gronwallBound_of_norm_deriv_right_le hu (fun t ht => (hd t ht).1)
    h₀ (fun t ht => (hd t ht).2) S ⟨hs,le_rfl⟩).trans_eq ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [gronwallBound_K0,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 hc.ne',gronwallBound_of_K_ne_0 hc.ne']
    ring

end Planar.Linearised
