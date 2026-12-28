module

public import SingleControl.PulseSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sampling estimate with the reconstructed nonlinear flux
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {A Γ : Set Plane} {ρ T D S : ℝ} {dom : Domain (interior A) Γ}
  {P z : ℝ → Scalar (interior A)} {Y : ℝ → H (interior A)}

def inserted (dom : Domain (interior A) Γ) (T ρ : ℝ) (P z : ℝ → Scalar (interior A))
    (Y : ℝ → H (interior A)) :=
  (Flux.times T ρ).indicator (fun t => Flux.extra dom (P t) (z t) (Y t))

theorem inserted_small (h : Flux.Bounds dom P z Y ρ T S D)
    (hT : 0 ≤ T-ρ^2) (hd : D^2 * √ρ ≤ 1/32) :
    (∫ t in Icc 0 T, ‖inserted dom T ρ P z Y t‖^2) ≤ (1+S)^2/32 := by
  have he : (fun t => ‖inserted dom T ρ P z Y t‖^2) =
      (Flux.times T ρ).indicator (fun t => ‖Flux.extra dom (P t) (z t) (Y t)‖^2) := by
    ext t
    by_cases ht : t ∈ Flux.times T ρ <;> simp [inserted,ht]
  rw [he,Flux.times,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc_left hT)]
  have hh := (sqrt_le_iff.mp h.squareBound).2
  refine hh.trans ?_
  rw [mul_pow,mul_pow,sq_sqrt (sqrt_nonneg _)]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (1+S))]

theorem sampled (dom : Domain (interior A) Γ) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ T B c h : ℝ, 0 ≤ T-ρ^2 → B*T ≤ 1/16 →
      0 ≤ c → h ≤ c*(T-ρ^2) → T-ρ^2 ≤ h →
      ∀ (P : ℝ → Scalar (interior A)) (u : Flow), TimePacket dom ρ C T P u →
      ∀ Y : ℝ → H (interior A), AEStronglyMeasurable Y (volume.restrict (Flux.times T ρ)) →
      (∀ᵐ t ∂volume.restrict (Flux.times T ρ), ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M) →
      ∀ (z U : ℝ → Scalar (interior A)) (G V F : ℝ → H (interior A)) (d : ℝ → ℝ),
      Lifted T B z U G V F (inserted dom T ρ P z Y) d →
      ∀ a : ℝ, Peak z (T-ρ^2) T a →
      h*a^2 ≤ c*(36*(1+B)^2+8)*(h + ∫ r in Icc 0 (T-ρ^2), ‖z r‖^2) := by
  obtain ⟨D,_,hd⟩ := Flux.nonlinear dom C M hC hM
  have ht : Tendsto (fun ρ : ℝ => D^2 * √ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).sqrt.const_mul (D^2)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    Ioo_mem_nhdsGT zero_lt_one] with ρ hρ hr
  intro T B c h h0 hT hc hh hgt P u hp Y hY hy z U G V F d q a ha
  have hg : T-ρ^2 ∈ Icc 0 T := ⟨h0,sub_le_self _ (sq_nonneg _)⟩
  have hm : AEStronglyMeasurable z (volume.restrict (Flux.times T ρ)) :=
    (q.old.mono (Icc_subset_Icc_left h0)).aestronglyMeasurable measurableSet_Icc
  have hv := hd ρ T hr.1 hr.2.le P u hp Y hY hy (a-1) (sub_nonneg.mpr ha.one_le)
    z hm ((ae_restrict_mem measurableSet_Icc).mono (fun _ ht => ha.upper ht))
  have hj := inserted_small hv h0 hρ.le
  rw [show 1+(a-1) = a by ring] at hj
  exact q.sample hg ha hT hj hc hh hgt

end SingleControl.Pulse.Cartesian.SlotEnergy
