module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic
public import ControlFoundations.FinalControlWindow
public import ControlFoundations.ForceDensity

/-!
# A rough prescribed force before the final control interval

This argument adapts the force approximation, mean balance and
final interval arguments (Apache-2.0). On the initial segment the solution
is constructed with a real space-time L² force. Only the projected force
on the final interval must have the additional spatial derivative at low
orders. The energy solution on the joined interval uses the original force.
-/

@[expose] public section
noncomputable section

namespace Planar.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open ControlFoundations.PhysicalObservations (physical)
open FlowAnalysis.PhysicalForcedReference (field)
open ControlFoundations.ForceProjection (project)
open ControlFoundations.WeakGluing (join join_terminal join_solution)
open ControlFoundations.FinalInterval (shift shift_admissible zero_admissible)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2}

/-- Existence with no spatial derivatives imposed on the external force.
The convergence criterion for smooth solutions involves only the L²
approximation error of that force. -/
theorem energy_existence {m : ℕ} (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs m T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ u, Solution ν T x f u := by
  obtain ⟨d, _, hd, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F _hc _hs _hm _he _hh hL using fun n =>
    ForceDensity.approximate hf hr (d n) (hd n)
  have hsmall : Tendsto
      (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hL n).le)
  obtain ⟨w, hw, hw'⟩ := EnergyApproximation.initial_sequence hx
  obtain ⟨_, _, _, U, hU, _⟩ := ForcedExistence.of_sequences hν hT
    (EnergyApproximation.memLp_data hf) w hw hw' F hsmall
  exact ⟨U, hU⟩

/-- The mean of the true solution at the switch, computed with the
prescribed L² force using constant spatial velocity tests. -/
theorem energy_mean {m : ℕ} (hT : 0 < T) (hx : Velocity x) (hf : MemL2Hs m T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hu : Solution ν T x f u) :
    mean (u T) = mean x + (∫ s in (0 : ℝ)..T, mean (f s)) := by
  have ht : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT.le
  funext i
  have hi : (∫ s in (0 : ℝ)..T, mean (f s)) i =
      (((∫ s in (0 : ℝ)..T, (mean (f s) i).re) : ℝ) : ℂ) := by
    let e : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hInt := (ForcedMean.integrable_mean hf).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← integral_complex_ofReal]
    refine (e.integral_comp_comm hInt).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hr] with s hs
    exact (ForcedMean.real_mean hs i).symm
  have htest := Momentum.solution_constant_test_balance hu (direction i) T ht
  simp only [Momentum.pairing_coordinate] at htest
  rw [Pi.add_apply, hi, ← ForcedMean.real_mean (hu.solenoidal T ht).1 i, htest,
    Complex.ofReal_add, ForcedMean.real_mean hx.1 i]

/-- Shift a single smooth compactly supported input and glue the two
physical energy solutions. -/
theorem join_scalar {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hu : Solution ν a x f u) (W : C(Torus, Registry.Plane))
    {α : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) α)
    (hk : HasCompactSupport α) (hs : tsupport α ⊆ Ioo 0 δ)
    {U : ℝ → L2} (hU : Solution ν δ (u a) (fun t => f (a + t) + α t • toL2 W) U) :
    ∃ β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Ioo a (a + δ) ∧
      Solution ν (a + δ) x (fun t => f t + β t • toL2 W) (join a u U) := by
  let c : Fin 2 → ℝ → ℝ := ![α, 0]
  have hc' : Admissible δ c := by
    intro i
    fin_cases i
    · exact ⟨hc, hk, hs⟩
    · exact zero_admissible δ 1
  have huv : Solution ν δ (u a)
      (totalForce (fun t => f (a+t)) (fun _ => W) c) U := by
    rw [ScalarForcing.collapse, show c 0 + c 1 = α from add_zero α]
    exact hU
  have hj := join_solution ha hδ hu huv
  rw [FinalControlWindow.join_total_force hc', ScalarForcing.collapse] at hj
  have hadm := shift_admissible ha.le hc'
  have hsup := FinalControlWindow.shift_support hc' a
  exact ⟨shift a c 0 + shift a c 1, (hadm 0).1.add (hadm 1).1,
    (hadm 0).2.1.add (hadm 1).2.1,
    (tsupport_add (shift a c 0) (shift a c 1)).trans (union_subset (hsup 0) (hsup 1)), hj⟩

/-- The final interval may be arbitrarily short. At r = 0 or 1, only
the solenoidal part on this interval still needs H¹ spatial regularity.
Both the physical mean and the controlled evolution use the unprojected
force across the entire interval. -/
theorem rough_prefix_control {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W : C(Torus, Registry.Plane), ScalarForcing.IsProfile ω W ∧
      ∀ ν a δ ε : ℝ, 0 < ν → 0 < a → 0 < δ → 0 < ε → ∀ r k : ℕ,
      ∀ f : ℝ → L2, MemL2Hs 0 (a + δ) f →
      (∀ᵐ t ∂volume.restrict (Icc 0 (a + δ)), IsReal (f t)) →
      MemL2Hs (max 2 r - 1) δ (fun t => project (f (a + t))) →
      ∀ x : L2, Velocity x → ∀ v : V r,
      mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..(a + δ), mean (f t)) →
      ∀ L : V r →L[ℝ] (Fin k → ℝ),
      ∃ β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ HasCompactSupport β ∧
        tsupport β ⊆ Ioo a (a + δ) ∧
        ∃ U : ℝ → L2, Solution ν (a + δ) x (fun t => f t + β t • toL2 W) U ∧
          ∃ y : V r, forget r y.val = U (a + δ) ∧
            hsNorm r (U (a + δ) - forget r v.val) < ε ∧ L y = L v := by
  obtain ⟨W, hW, control⟩ := periodic_control hω hne
  refine ⟨W, hW, ?_⟩
  intro ν a δ ε hν ha hδ hε r k f hf hr hp x hx v hm L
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
    control ν δ ε hν hδ hε r k _ hforce (u a)
      (hu.solenoidal a (right_mem_Icc.mpr ha.le)) v hmean L
  have htU : Solution ν δ (u a) (fun t => f (a+t) + α t • toL2 W) U := by
    refine ForceProjection.solution_congr ?_ hU.1
    exact Eventually.of_forall fun t => by
      rw [map_add, map_add, ForceProjection.project_idempotent]
  obtain ⟨β, hb, hb', hsup, hjoin⟩ := join_scalar ha hδ hu W hc hk hs htU
  refine ⟨β, hb, hb', hsup, join a u U, hjoin, y, ?_, ?_, hL⟩
  · rw [join_terminal a δ hδ, hy]
  · rw [join_terminal a δ hδ]
    exact he

end Planar.Periodic
