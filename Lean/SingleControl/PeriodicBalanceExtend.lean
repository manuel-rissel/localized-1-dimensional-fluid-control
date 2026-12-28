module
public import SingleControl.PeriodicBalanceChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Energy chain on the actual time interval -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {T : ℝ} {A : ℝ → ℝ} {G : ℝ → V1 → ℝ} {z : ℝ → L2} {y : ℝ → V1}
local notation "μ" => volume.restrict (Icc (0:ℝ) T)

private theorem flux_extension (hT : 0 ≤ T) (A : ℝ → ℝ) (u : ℝ) :
    (∫ s in (0:ℝ)..u, (Icc 0 T).indicator A s) =
      ∫ s in (0:ℝ)..min (max u 0) T, A s := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_of_le (le_min hu hT), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Icc_inter_Icc, sup_idem]
  · rw [max_eq_right hu, min_eq_left hT, intervalIntegral.integral_same,
      intervalIntegral.integral_of_ge hu, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, sup_eq_right.mpr hu,
      inf_eq_left.mpr hT]
    simp



theorem interval_chain (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 μ) (hg : ∀ v, IntegrableOn (fun t => G t v) (Icc 0 T))
    (hm : ∀ t v, |G t v| ≤ A t * ‖v.val‖)
    (he : ∀ t v w, |G t v - G t w| ≤ A t * dist v w)
    (hy : MemLp (fun t => (y t).val) 2 μ)
    (hv : Integrable (fun t => G t (y t)) μ)
    (hu : (fun t => (y t).val.val) =ᵐ[μ] z)
    (hi : ∀ v : V1, ∀ s ∈ Icc 0 T, pairing (z s) v.val.val = pairing (z 0) v.val.val +
      ∫ r in (0:ℝ)..s, G r v)
    (hD : ∃ D : Set V1, D.Countable ∧ ∀ᵐ t ∂μ, y t ∈ closure D)
    {b : ℝ} (hb : b ∈ Icc 0 T) :
    ‖z b‖^2 - ‖z 0‖^2 = 2 * (∫ r in (0:ℝ)..b, G r (y r)) := by
  have hT := hb.1.trans hb.2
  let c (t : ℝ) := min (max t 0) T
  have hc (t : ℝ) : c t ∈ Icc 0 T := ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hi' {t : ℝ} (ht : t ∈ Icc 0 T) : c t = t := by
    simp only [c,max_eq_left ht.1,min_eq_left ht.2]
  let w := z ∘ c
  let B := (Icc 0 T).indicator A
  let H := fun t v => (Icc 0 T).indicator (fun r => G r v) t
  have hw : Continuous w :=
    hz.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hc
  have hB : Integrable B :=
    (integrable_indicator_iff measurableSet_Icc).mpr (ha.integrable (by norm_num))
  have hB' : Integrable (fun t => B t ^ 2) := by
    have hk : MemLp B 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr ha
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have hH (v : V1) : Integrable (fun t => H t v) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hg v)
  have hm' : ∀ t v, |H t v| ≤ B t * ‖v.val‖ := by
    intro t v
    by_cases ht : t ∈ Icc 0 T
    · simpa only [H,B,indicator_of_mem ht] using hm t v
    · simp [H,B,indicator_of_notMem ht]
  have he' : ∀ t v u, |H t v - H t u| ≤ B t * dist v u := by
    intro t v u
    by_cases ht : t ∈ Icc 0 T
    · simpa only [H,B,indicator_of_mem ht] using he t v u
    · simp [H,B,indicator_of_notMem ht]
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hb.2
  have hy' := ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hv' : IntegrableOn (fun t => H t (y t)) (Icc 0 b) := by
    refine (hv.mono_measure (Measure.restrict_mono hsub le_rfl)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (indicator_of_mem (hsub ht) (fun r => G r (y t))).symm
  have hp : ∀ᵐ t ∂volume.restrict (Icc 0 b), frozenTest w H t (y t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hu] with t ht ht'
    change (y t).val.val = z t at ht'
    intro s
    have h₁ := hi (y t) (c s) (hc s)
    have h₂ := hi (y t) t (hsub ht)
    simp only [ht'] at h₁ h₂
    simp only [w,Function.comp_apply,hi' (hsub ht),h₁,h₂,primitiveAt,H,flux_extension hT]
    unfold c
    rw [max_eq_left ht.1,min_eq_left (hsub ht).2]
    ring
  obtain ⟨D,hcD,hr⟩ := hD
  have h := chain hb.1 hw hB hB' hH hm' he' hy' hv' hp
    ⟨D,hcD,ae_restrict_of_ae_restrict_of_subset hsub hr⟩
  have hq : (∫ r in (0:ℝ)..b, H r (y r)) = ∫ r in (0:ℝ)..b, G r (y r) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.1]
    intro t ht
    exact indicator_of_mem (hsub ht) (fun r => G r (y t))
  rw [hq] at h
  simpa only [w,Function.comp_apply,hi' hb,hi' (left_mem_Icc.mpr hT)] using h

end SingleControl.PeriodicBalance
