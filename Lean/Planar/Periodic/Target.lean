module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.LowOrder

/-!
# Reduction of the periodic target problem at low regularity

Here the target uses max(1,r) − 1 derivatives of the prescribed force.
The reduction isolates real solenoidal forces that fail the H¹ condition
on every terminal interval. The profile is kept fixed in both directions.
The joining argument specialises the final-interval
construction (Apache-2.0) to one prescribed chart.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open ControlFoundations.ForceProjection (project)
open ControlFoundations.WeakGluing (join join_terminal)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

/-- The energy solution and both endpoint conclusions of (2.7). -/
def Hits {r k : ℕ} (W : C(Torus, Registry.Plane)) (ν T ε : ℝ)
    (f : ℝ → L2) (x : L2) (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) : Prop :=
  ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
    tsupport α ⊆ Ioo 0 T ∧
    ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
      ∃ y : V r, forget r y.val = u T ∧
        hsNorm r (u T - forget r v.val) < ε ∧ L y = L v

/-- The full assertion at one fixed spatial profile. -/
def AllOrders (W : C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, 1 ≤ k →
  ∀ f : ℝ → L2, MemL2Hs (max 1 r - 1) T f →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
  ∀ L : V r →L[ℝ] (Fin k → ℝ), Hits W ν T ε f x v L

/-- Theorem 2.3, including the choice of the profile before the data. -/
def Target (ω : Set Torus) : Prop :=
  ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧ AllOrders W

def RegularTail (T : ℝ) (g : ℝ → L2) : Prop :=
  ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ a + δ = T ∧
    MemL2Hs 1 δ (fun t => g (a + t))

/-- Only r = 0 and r = 1, only solenoidal forces, and only those for
which there is no terminal interval with one square-integrable derivative. -/
def LowOrderReachability (W : C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T ε : ℝ, 0 < ν → 0 < T → 0 < ε → ∀ r k : ℕ, r ≤ 1 → 1 ≤ k →
  ∀ g : ℝ → L2, MemL2Hs 0 T g →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (g t)) →
  (∀ t, IsWeaklySolenoidal (g t)) → ¬ RegularTail T g →
  ∀ x : L2, Velocity x → ∀ v : V r,
  mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (g t)) →
  ∀ L : V r →L[ℝ] (Fin k → ℝ), Hits W ν T ε g x v L

/-- A potential part of any size does not change the controlled velocity. -/
theorem restore_force {W : C(Torus, Registry.Plane)} {ν T ε : ℝ} {r k : ℕ}
    {f : ℝ → L2} {x : L2} {v : V r} {L : V r →L[ℝ] (Fin k → ℝ)}
    (h : Hits W ν T ε (fun t => project (f t)) x v L) :
    Hits W ν T ε f x v L := by
  obtain ⟨α, hc, hk, hs, u, hu, ht⟩ := h
  refine ⟨α, hc, hk, hs, u, ForceProjection.solution_congr ?_ hu, ht⟩
  exact Eventually.of_forall fun t => by
    rw [map_add, map_add, ForceProjection.project_idempotent]

variable {ω : Set Torus} (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b)
  (hsmall : 10 * b < 1) (hl : ControlRegionGeometry.localizationSet z b ⊆
    (PeriodGeometry.torusScale period_pos) ⁻¹' ω)

include hsmall hl in
/-- Keep the prescribed chart and its scalar input while shortening the
regular part of the argument to a final interval. -/
theorem chart_tail {ν T ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hε : 0 < ε)
    {r k : ℕ} (horder : r ≤ 1) {f : ℝ → L2} (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hreg : RegularTail T (fun t => project (f t)))
    {x : L2} (hx : Velocity x) (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    (L : V r →L[ℝ] (Fin k → ℝ)) :
    Hits (ScalarForcing.field z hb) ν T ε f x v L := by
  obtain ⟨a, δ, ha, hδ, rfl, htail⟩ := hreg
  let W := ScalarForcing.field z hb
  have h2 : r ≤ 2 := horder.trans (by decide)
  have hp : MemL2Hs (max 2 r - 1) δ (fun t => project (f (a+t))) := by
    rw [max_eq_left h2]
    exact htail
  have ht := (lt_add_of_pos_right a hδ).le
  have hfa : MemL2Hs 0 a f := by
    simpa only [zero_add] using
      (ForceCost.shift_mem hf (a := 0) (d := a) le_rfl (by simpa using ht))
  have hra : ∀ᵐ t ∂volume.restrict (Icc 0 a), IsReal (f t) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) hr
  obtain ⟨u, hu⟩ := energy_existence hν ha hx hfa hra
  have hforce : PrescribedForce r δ (fun t => project (f (a+t))) := by
    refine ⟨hp, ?_⟩
    have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
      (show Icc a (a+δ) ⊆ Icc 0 (a+δ) from Icc_subset_Icc_left ha.le)
    filter_upwards [(ForceCost.translate a δ).quasiMeasurePreserving.ae
      (hr.filter_mono (ae_mono hμ))] with t ht'
    exact ForceProjection.project_real ht'
  have hmean : mean (forget r v.val) = mean (u a) +
      (∫ t in (0:ℝ)..δ, mean (project (f (a+t)))) := by
    have hi := ForcedMean.integrable_mean hf
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
      (hi.mono_set (Icc_subset_Icc_right ht))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hi.mono_set (Icc_subset_Icc_left ha.le))
    simp only [ForceProjection.project_mean]
    rw [hm, energy_mean ha hx hfa hra hu,
      intervalIntegral.integral_comp_add_left (fun t => mean (f t)) a, add_zero,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  obtain ⟨α, hc, hk, hs, U, hU, y, hy, he, hL⟩ :=
    steer_chart z hb hsmall hl hν hδ hε hforce
      (hu.solenoidal a (right_mem_Icc.mpr ha.le)) v hmean L
  have htU : Solution ν δ (u a) (fun t => f (a+t) + α t • toL2 W) U := by
    refine ForceProjection.solution_congr ?_ hU.1
    exact Eventually.of_forall fun t => by
      rw [map_add, map_add, ForceProjection.project_idempotent]
  obtain ⟨β, hβ, hβ', hsup, hjoin⟩ := join_scalar ha hδ hu W hc hk hs htU
  refine ⟨β, hβ, hβ', hsup.trans (Ioo_subset_Ioo_left ha.le), join a u U, hjoin, y, ?_, ?_, hL⟩
  · rw [join_terminal a δ hδ, hy]
  · rw [join_terminal a δ hδ]
    exact he

include hsmall hl in
/-- At a fixed chart the low-order condition is necessary and
sufficient. The forward direction uses no smoothness beyond the target. -/
theorem chart_reduction :
    AllOrders (ScalarForcing.field z hb) ↔ LowOrderReachability (ScalarForcing.field z hb) := by
  constructor
  · intro h ν T ε hν hT hε r k hr hk g hg hreal _ _ x hx v hm L
    have hf : MemL2Hs (max 1 r - 1) T g := by
      rw [max_eq_left hr]
      exact hg
    exact h ν T ε hν hT hε r k hk g hf hreal x hx v hm L
  · intro h ν T ε hν hT hε r k hk f hf hreal x hx v hm L
    by_cases hr : 2 ≤ r
    · have h1 : 1 ≤ r := le_trans (by decide : 1 ≤ (2 : ℕ)) hr
      have hforce : PrescribedForce r T f :=
        ⟨by simpa only [max_eq_right hr, max_eq_right h1] using hf, hreal⟩
      obtain ⟨α, hc, hs, ht, u, hu, hy⟩ :=
        steer_chart z hb hsmall hl hν hT hε hforce hx v hm L
      exact ⟨α, hc, hs, ht, u, hu.1, hy⟩
    · have h1 : r ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hr)
      rw [max_eq_left h1] at hf
      have hf0 : MemL2Hs 0 T f := hf
      by_cases ht : RegularTail T (fun t => project (f t))
      · exact chart_tail z hb hsmall hl hν hT hε h1 hf0 hreal ht hx v hm L
      · apply restore_force
        refine h ν T ε hν hT hε r k h1 hk _ (ForceProjection.project_memL2Hs hf0)
          ?_ (fun t => (ForceProjection.project_iff _).mp
            (ForceProjection.project_idempotent _)) ht x hx v ?_ L
        · filter_upwards [hreal] with t htr
          exact ForceProjection.project_real htr
        · simpa only [ForceProjection.project_mean] using hm

include hsmall hl in
/-- The profile in the assumption and the profile used in the solution
are the very same sum of the three vortices. -/
theorem target_of_low_order (h : LowOrderReachability (ScalarForcing.field z hb)) :
    Target ω :=
  ⟨ScalarForcing.field z hb, ScalarForcing.profile z hb hsmall hl,
    (chart_reduction z hb hsmall hl).mpr h⟩

end Planar.Periodic
