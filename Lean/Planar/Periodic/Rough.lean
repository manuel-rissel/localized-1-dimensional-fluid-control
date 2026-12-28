module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Target
public import ControlFoundations.ForceCauchy
public import ControlFoundations.ForcedFlowPhysical
public import ControlFoundations.DelayedBounds

/-!
# Selection of a late H² datum with a small remaining force

Theorem 2.3 and Appendix A. The forcing has order zero throughout this
argument. The initial energy solution can be cut at a time arbitrarily
close to the final time with a genuine H² trace at the cut. Both the
remaining time and the integral of the squared force can be made small.
The reference sequence construction adapts ControlFoundations.DelayedBounds
and ControlFoundations.ForceDensity (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (physical)
open FlowAnalysis.PhysicalForcedReference (field)
open ControlFoundations.WeakGluing (join join_terminal)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {x : L2} {f : ℝ → L2}

/-- The same smooth sequence supplies the physical limit and the
cost on every translated subinterval, including for rough forces. -/
theorem order_one_approx (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ F, ForceCost.Approx 1 T f F := by
  obtain ⟨d, _, hd, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F _hc _hs _hm he hH hL using fun n =>
    ForceDensity.approximate hf hr (d n) (hd n)
  have hlim' : Tendsto (fun n => period^2 * d n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (period^2)
  have hhigh : Tendsto
      (fun n => ∫ t in Icc 0 T, hsNorm 0 (physical (field (F n) t) - f t) ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hH n).le)
  have hsmall : Tendsto
      (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hL n).le)
  exact ⟨F,hf,he,hhigh,hsmall⟩

/-- The simultaneous high-order approximation data can be constructed
at phase order one using only order zero convergence of the drive. -/
theorem order_one_data (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ u, Solution ν T x f u ∧ Nonempty (DelayedBounds.Data 1 ν T x f u) := by
  obtain ⟨F,hF⟩ := order_one_approx hf hr
  have hsmall := hF.energy
  have hhigh := hF.sobolev
  obtain ⟨hC, hB⟩ := ForceDensity.normalized_bounds hf F hhigh
  obtain ⟨w, hw, hw'⟩ := EnergyApproximation.initial_sequence hx
  obtain ⟨v, hv₀, hvF, u, hu, he, _⟩ := ForcedExistence.of_sequences hν hT
    (EnergyApproximation.memLp_data hf) w hw hw' F hsmall
  refine ⟨u, hu, ⟨v, ?_, ?_, he, ?_, ?_⟩⟩
  · simpa only [EnergyApproximation.velocity, hv₀] using hw'
  · simpa only [EnergyApproximation.drive, hvF] using hsmall
  · simpa only [hvF] using hC
  · simpa only [hvF] using hB

/-- H² regularity in space-time after every positive delay for the same
energy solution, with the full prescribed force. -/
theorem delayed_order_two (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ u, Solution ν T x f u ∧ ∀ b ∈ Ioc (0:ℝ) T,
      (∀ᵐ t ∂volume.restrict (Icc b T), MemHs 2 (u t)) ∧
        IntegrableOn (fun t => hsNorm 2 (u t) ^ 2) (Icc b T) := by
  obtain ⟨u, hu, ⟨d⟩⟩ := order_one_data hν hT hx hf hr
  exact ⟨u, hu, fun _ hb => d.higher hν le_rfl hb⟩

/-- The switch is chosen before the controls. The solution from the
initial datum has a regular trace there and the shifted problem retains
the prescribed velocity mean. -/
theorem late_switch (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ a + δ = T ∧ δ < ρ ∧
      MemL2Hs 0 δ (fun t => f (a+t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 δ), IsReal (f (a+t))) ∧
      (∫ t in (0:ℝ)..δ, hsNorm 0 (f (a+t)) ^ 2) < ρ ∧
      ∃ u, Solution ν a x f u ∧ Velocity (u a) ∧ MemHs 2 (u a) ∧
        mean (u a) + (∫ t in (0:ℝ)..δ, mean (f (a+t))) =
          mean x + (∫ t in (0:ℝ)..T, mean (f t)) := by
  obtain ⟨u, hu, hs⟩ := delayed_order_two hν hT hx hf hr
  obtain ⟨d, hd, hd'⟩ := ForceBochner.short_integral hT.le hf ρ hρ
  let b := max (T / 2) (T - min ρ d)
  have hb : 0 < b := (half_pos hT).trans_le (le_max_left _ _)
  have hbt : b < T := max_lt (half_lt_self hT) (sub_lt_self T (lt_min hρ hd))
  have hp : volume (Ioo b T) ≠ 0 := by
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    exact sub_pos.mpr hbt
  obtain ⟨a, ha, h2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hs b ⟨hb,hbt.le⟩).1)
  have ha₀ := hb.trans ha.1
  have hδ := sub_pos.mpr ha.2
  have hsmall : T-a < min ρ d := by
    have h := lt_of_le_of_lt (le_max_right (T/2) (T - min ρ d)) ha.1
    linarith
  have hsum : a + (T-a) = T := by abel
  have hfa : MemL2Hs 0 a f := by
    simpa only [zero_add] using
      (ForceCost.shift_mem hf (a := 0) (d := a) le_rfl (by simpa using ha.2.le))
  have hra : ∀ᵐ t ∂volume.restrict (Icc 0 a), IsReal (f t) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ha.2.le) hr
  have hua := ForcedEvolution.solution_restrict hu ha.2.le
  refine ⟨a, T-a, ha₀, hδ, hsum, hsmall.trans_le (min_le_left _ _),
    ForceCost.shift_mem hf ha₀.le hsum.le, ?_, ?_, u, hua,
    hu.solenoidal a ⟨ha₀.le,ha.2.le⟩, h2, ?_⟩
  · have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
      (show Icc a (a+(T-a)) ⊆ Icc 0 T from Icc_subset_Icc ha₀.le hsum.le)
    exact (ForceCost.translate a (T-a)).quasiMeasurePreserving.ae (hr.filter_mono (ae_mono hμ))
  · rw [intervalIntegral.integral_comp_add_left (fun t => hsNorm 0 (f t) ^ 2) a,
      add_zero, hsum]
    exact hd' a T ha₀.le le_rfl ha.2.le (hsmall.trans_le (min_le_right _ _))
  · have hi := ForcedMean.integrable_mean hf
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha₀.le).mpr
      (hi.mono_set (Icc_subset_Icc_right ha.2.le))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2.le).mpr
      (hi.mono_set (Icc_subset_Icc_left ha₀.le))
    rw [energy_mean ha₀ hx hfa hra hua,
      intervalIntegral.integral_comp_add_left (fun t => mean (f t)) a, add_zero, hsum,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

theorem no_regular_tail_shift (hf : ¬ RegularTail T f)
    {a δ : ℝ} (ha : 0 < a) (hsum : a + δ = T) :
    ¬ RegularTail δ (fun t => f (a+t)) := by
  rintro ⟨b, η, hb, hη, h, hreg⟩
  refine hf ⟨a+b, η, add_pos ha hb, hη, by rw [add_assoc, h, hsum], ?_⟩
  simpa only [add_assoc] using hreg

end Planar.Periodic
