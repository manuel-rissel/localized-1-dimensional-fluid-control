module
public import SingleControl.ListMasksLimit

/-! # Alternating smooth masks for the joint extension -/
@[expose] public noncomputable section
namespace SingleControl.Joint
open Filter Set MeasureTheory Function
open scoped Topology ContDiff

theorem Mask.fast_smooth (b : Mask) (n : ℕ) : ContDiff ℝ ∞ (b.fast n) :=
  b.smooth.comp (contDiff_const.mul contDiff_id)

theorem two_masks {T : ℝ} (ht : 0 < T) : ∃ b d : ℕ → ℝ → ℝ, ∃ C : ℝ,
    (∀ n, ContDiff ℝ ∞ (b n) ∧ ContDiff ℝ ∞ (d n)) ∧
    (∀ n t, |b n t| ≤ C ∧ |d n t| ≤ C) ∧
    (∀ n, Disjoint (tsupport (b n)) (tsupport (d n))) ∧
    (∀ D : ℝ → ℝ, Continuous D → ∀ t ∈ Icc 0 T,
      Tendsto (fun n => ∫ s in (0:ℝ)..t, b n s * D s) atTop (𝓝 (∫ s in (0:ℝ)..t, D s))) ∧
    (∀ D : ℝ → ℝ, Continuous D → ∀ t ∈ Icc 0 T,
      Tendsto (fun n => ∫ s in (0:ℝ)..t, d n s * D s) atTop (𝓝 (∫ s in (0:ℝ)..t, D s))) := by
  obtain ⟨b,d,h⟩ := pair_masks
  obtain ⟨B,_,hb⟩ := period_bound b.smooth.continuous b.periodic
  obtain ⟨D,_,hd⟩ := period_bound d.smooth.continuous d.periodic
  refine ⟨b.fast, d.fast, max B D + T, (fun n => ⟨b.fast_smooth n,d.fast_smooth n⟩),
    ?_, h, (fun _ hD t _ => b.continuous_test hD t), (fun _ hD t _ => d.continuous_test hD t)⟩
  intro n t
  exact ⟨(hb _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right ht.le)),
    (hd _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right ht.le))⟩

end SingleControl.Joint

