module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.AllOrders

/-!
# The final time window for Theorem 2.3

Free evolution on the initial interval transports the mean constraint to
the left endpoint of the prescribed control interval. Gluing preserves the
original, unprojected force on both subintervals.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open ControlFoundations.WeakGluing (join join_terminal)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

/-- The same profile works for every choice of initial waiting time. -/
def FinalWindows (W : C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T a ε : ℝ, 0 < ν → 0 ≤ a → a < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ L : V r →L[ℝ] (Fin k → ℝ),
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo a T ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
        ∃ y : V r, forget r y.val = u T ∧
          hsNorm r (u T - forget r v.val) < ε ∧ L y = L v

theorem AllOrders.windows {W : C(Torus, Registry.Plane)} (h : AllOrders W) :
    FinalWindows W := by
  intro ν T a ε hν ha haT hε r k hk f hf hr x hx v hm L
  rcases ha.eq_or_lt with he | ha
  · subst a
    exact h ν T ε hν haT hε r k hk f hf hr x hx v hm L
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ T = a + δ :=
    ⟨T-a, sub_pos.mpr haT, (add_sub_cancel _ _).symm⟩
  have ht := haT.le
  have hfa : MemL2Hs (max 1 r - 1) a f := by
    simpa only [zero_add] using
      (ForceCost.shift_mem hf (a := 0) (d := a) le_rfl (by simpa using ht))
  have hra : ∀ᵐ t ∂volume.restrict (Icc 0 a), IsReal (f t) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) hr
  obtain ⟨u, hu⟩ := energy_existence hν ha hx hfa hra
  have htail : ∀ᵐ t ∂volume.restrict (Icc 0 δ), IsReal (f (a+t)) := by
    have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
      (show Icc a (a+δ) ⊆ Icc 0 (a+δ) from Icc_subset_Icc_left ha.le)
    exact (ForceCost.translate a δ).quasiMeasurePreserving.ae
      (hr.filter_mono (ae_mono hμ))
  have hmean : mean (forget r v.val) = mean (u a) +
      (∫ t in (0:ℝ)..δ, mean (f (a+t))) := by
    have hi := ForcedMean.integrable_mean hf
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
      (hi.mono_set (Icc_subset_Icc_right ht))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hi.mono_set (Icc_subset_Icc_left ha.le))
    rw [hm, energy_mean ha hx hfa hra hu,
      intervalIntegral.integral_comp_add_left (fun t => mean (f t)) a, add_zero,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  obtain ⟨α, hc, hcpt, hs, U, hU, y, hy, he, hL⟩ :=
    h ν δ ε hν hδ hε r k hk (fun t => f (a+t)) (ForceCost.shift_mem hf ha.le le_rfl)
      htail (u a) (hu.solenoidal a (right_mem_Icc.mpr ha.le)) v hmean L
  obtain ⟨β, hβ, hβ', hsup, hjoin⟩ := join_scalar ha hδ hu W hc hcpt hs hU
  refine ⟨β, hβ, hβ', hsup, join a u U, hjoin, y, ?_, ?_, hL⟩
  · rw [join_terminal a δ hδ, hy]
  · rw [join_terminal a δ hδ]
    exact he

theorem periodic_window {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧ FinalWindows W := by
  obtain ⟨W, hp, hw⟩ := theorem_2_3 hω hne
  exact ⟨W, hp, hw.windows⟩

end Planar.Periodic
