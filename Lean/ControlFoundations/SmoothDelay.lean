module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DelayedControlCoefficients

/-!
# Time translation after free regularization

If the controlled part vanishes near the ends of its interval, prepending
a zero control is exactly time translation on the entire real line.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothDelay
open Set FlowAnalysis.DelayedControlCoefficients

theorem shift {N : ℕ} {T τ : ℝ} (hτ : 0 ≤ τ) {c : ℝ → Fin N → ℝ}
    (hd : ContDiff ℝ (⊤ : ℕ∞) c) (hs : tsupport c ⊆ Ioo 0 T) :
    ContDiff ℝ (⊤ : ℕ∞) (delay τ c) ∧ tsupport (delay τ c) ⊆ Ioo 0 (τ+T) := by
  have he : delay τ c = fun t => c (t-τ) := by
    funext t
    rcases le_or_gt t τ with ht | ht
    · rw [delay_of_le _ _ ht]
      exact Eq.symm (by_contra fun hn =>
        (not_lt_of_ge (sub_nonpos.mpr ht)) (hs (subset_tsupport c hn)).1)
    · exact delay_of_lt τ c ht
  rw [he]
  refine ⟨hd.comp (contDiff_id.sub contDiff_const), ?_⟩
  have hsub : tsupport (fun t => c (t-τ)) ⊆ (fun t => t-τ) ⁻¹' tsupport c := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    exact fun _ ht => subset_tsupport c ht
  intro t ht
  have h := hs (hsub ht)
  change 0 < t-τ ∧ t-τ < T at h
  exact ⟨by linarith, by linarith⟩

end ControlFoundations.SmoothDelay
