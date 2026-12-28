module
public import SingleControl.PeriodicQuantitativeLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform propagation of the higher Sobolev estimates -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open PhysicalHighBootstrap SobolevDerivativeBounds HigherEnergyEvolution
open FourierSobolevEnergy SobolevLens PhysicalStress
open ControlFoundations ControlFoundations.ForcedHighBounds ControlFoundations.ForcedStability

theorem energy_floor (m : ℕ) (hm : 2 ≤ m) (hl : 0 < l) (hν : l ≤ ν)
    (w f : SmoothField) (hw : ∀ p, divergence (w : (ℝ × ℝ) → ℝ × ℝ) p = 0) :
    energyRate m ν w f + diffusion m l * ‖realize (m+1) w‖ ^ 2 ≤
      (l + selfRate m l + selfRate m l * ‖realize m w‖ ^ 2) * energy m w +
        cost m l * ‖realize (m-1) f‖ ^ 2 := by
  refine le_trans (add_le_add ?_ le_rfl) (derivative_bound m hm hl w f hw)
  rw [energyRate_eq m ν w f hw,energyRate_eq m l w f hw]
  linarith only [mul_le_mul_of_nonneg_right hν (dissipation_nonneg m w)]

/-- Integrated bound on an arbitrary final subinterval. -/
theorem integrated_floor (m : ℕ) (hm : 2 ≤ m) {l a T : ℝ} (hl : 0 < l)
    (ha : a ∈ Icc 0 T) (hν : l ≤ ν) (v : Reference ν T) {t : ℝ} (ht : t ∈ Icc a T) :
    energy m (v.state t) + diffusion m l *
      (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤
      Real.exp ((T-a) * (l + selfRate m l) +
        selfRate m l * ∫ s in Icc a T, ‖realize m (v.state s)‖ ^ 2) *
      (energy m (v.state a) +
        cost m l * ∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have he (s : ℝ) (hs : s ∈ Icc a T) := energy_hasDerivAt m ν v.state (field v.force s) s
    (v.hasDerivAt m s (hsub hs))
  have hEc : ContinuousOn (fun s => energy m (v.state s)) (Icc a T) :=
    fun s hs => (he s hs).continuousAt.continuousWithinAt
  have hc (k : ℕ) : ContinuousOn (fun s => ‖realize k (v.state s)‖ ^ 2) (Icc a T) := ((v.state_continuousOn k).mono hsub).norm.pow 2
  have hf : Continuous (fun s => ‖realize (m-1) (field v.force s)‖ ^ 2) := (field_contDiff v.force (m-1)).continuous.norm.pow 2
  have hA := selfRate_nonneg m hl
  have hD := (diffusion_pos m hl).le
  have hF := cost_nonneg m hl
  have h := ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := fun s => energyRate m ν (v.state s) (field v.force s))
    (A := fun s => l + selfRate m l + selfRate m l * ‖realize m (v.state s)‖ ^ 2)
    (H := fun s => diffusion m l * ‖realize (m+1) (v.state s)‖ ^ 2)
    (F := fun s => cost m l * ‖realize (m-1) (field v.force s)‖ ^ 2)
    hEc (energy_nonneg _ _) (fun s hs _ => he s (Ioo_subset_Icc_self hs))
    ((continuousOn_const.add (continuousOn_const.mul (hc m))).integrableOn_compact isCompact_Icc)
    ((hc (m+1)).integrableOn_compact isCompact_Icc |>.const_mul (diffusion m l))
    (hf.integrableOn_Icc.const_mul (cost m l))
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun s hs _ => continuousAt_const.add (continuousAt_const.mul
      ((v.state_continuousAt m (hsub (Ioo_subset_Icc_self hs))).norm.pow 2)))
    (fun s hs _ => continuousAt_const.mul
      ((v.state_continuousAt (m+1) (hsub (Ioo_subset_Icc_self hs))).norm.pow 2))
    (fun _ _ _ => continuousAt_const.mul hf.continuousAt)
    (fun s hs _ => energy_floor m hm hl hν _ _ (v.divergence s (hsub (Ioo_subset_Icc_self hs)))) ht
  have hi := (hc m).intervalIntegrable_of_Icc (μ := volume) ha.2
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (selfRate m l)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h
  simpa only [intervalIntegral.integral_of_le ha.2, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc] using h

/-- One regularity step from an integral bound at the current order. -/
theorem high_step (m : ℕ) (hm : 2 ≤ m) {l T : ℝ} (hl : 0 < l) (M F J : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2) ≤ F →
      (∫ s in Icc a T, ‖realize m (v.state s)‖ ^ 2) ≤ J →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  let K := Real.exp (T * (l + selfRate m l) + selfRate m l * J) *
    (derivativeEnergyConstant m * M + cost m l * F)
  refine ⟨max 0 (max (energyScale m * K) (K / diffusion m l)), le_max_left _ _, ?_⟩
  intro ν hν v a ha hv hf hj
  have hA := selfRate_nonneg m hl
  have hD := diffusion_pos m hl
  have hF := cost_nonneg m hl
  have hstart : energy m (v.state a) ≤ derivativeEnergyConstant m * M :=
    (derivative_energy_le_norm_sq m (ofPeriodicPlanar (v.state a) (smooth _) (periodic _))).trans
      (mul_le_mul_of_nonneg_left hv (derivativeEnergyConstant_nonneg _))
  have hbound (t : ℝ) (ht : t ∈ Icc a T) :
      energy m (v.state t) + diffusion m l *
        (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ K := by
    refine (integrated_floor m hm hl ha hν v ht).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right (sub_le_self _ ha.1) (add_nonneg hl.le hA))
      (mul_le_mul_of_nonneg_left hj hA)))
      (add_le_add hstart (mul_le_mul_of_nonneg_left hf hF))
      (add_nonneg (energy_nonneg _ _) (mul_nonneg hF (integral_nonneg (fun _ => sq_nonneg _))))
      (Real.exp_pos _).le
  constructor
  · intro t ht
    apply le_max_of_le_right
    apply le_max_of_le_left
    refine (norm_sq_le_energy m (v.state t)).trans (mul_le_mul_of_nonneg_left ?_ (energyScale_nonneg _))
    exact (le_add_of_nonneg_right (mul_nonneg hD.le (integral_nonneg (fun _ => sq_nonneg _)))).trans
      (hbound t ht)
  · apply le_max_of_le_right
    apply le_max_of_le_right
    rw [le_div_iff₀ hD, mul_comm]
    exact (le_add_of_nonneg_left (energy_nonneg m _)).trans (hbound T (right_mem_Icc.mpr ha.2))


end SingleControl.PeriodicQuantitative
