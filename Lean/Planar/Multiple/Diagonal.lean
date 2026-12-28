module

public import Planar.Multiple.Clock

/-! # Uniform short-time convergence on the entire time triangle -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

open Passage
open Seed (Advance)
variable {s t r : ℝ} {v u z : X Ω} {a : EnergyVelocity Ω ν T (val Ω v) F}

private theorem tiny_work (hT : 0 ≤ T) (hf : MemLp F 2 τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
      dist (∫ r in s..t, ‖F r‖^2) 0 < ε := by
  let f := fun s => ‖F s‖^2
  have hi : IntegrableOn f (Icc 0 T) := hf.integrable_norm_pow (by norm_num)
  let W := fun t => ∫ s in (0:ℝ)..t, f s
  have hc : ContinuousOn W (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn f (uIcc 0 T) volume by rwa [uIcc_of_le hT])
    rw [uIcc_of_le hT] at hp
    exact hp
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hs hst ht h
  have he : (∫ r in s..t, f r) = W t - W s := by
    have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.mono_set (Icc_subset_Icc_right (hst.trans ht)))
    have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hi.mono_set (Icc_subset_Icc hs ht))
    exact eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals hl hr)
  have hx := hd t ⟨hs.trans hst,ht⟩ s ⟨hs,hst.trans ht⟩
    (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]; exact h)
  rw [dist_zero_right,he,← dist_eq_norm]
  exact hx

theorem uniform_idle [CompactSpace K] (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (hf : MemLp F 2 τ) (V : C(K,X Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
      ∀ U : C(K,X Ω), dist U V < δ → ∀ k z, Link ν F s t (U k) z → dist z (V k) < ε := by
  let R := reconstruction dom.curl_bijective
  obtain ⟨η,hη,hr⟩ := Metric.uniformContinuous_iff.mp R.toContinuousLinearMap.uniformContinuous ε hε
  have hh := half_pos hη
  obtain ⟨ρ,hρ,hp⟩ := Metric.eventually_nhds_iff.mp (uniform_price dom ν V hh)
  obtain ⟨d,hd,he⟩ := tiny_work hT hf hρ
  refine ⟨min d (min ρ ε),by positivity,?_⟩
  intro s t hs hst ht h U hu k z hz
  rcases hst.eq_or_lt with rfl|hst
  · rw [← Link.zero.mp hz]
    exact (ContinuousMap.dist_apply_le_dist k).trans_lt (lt_min_iff.mp (lt_min_iff.mp hu).2).2
  have hw := he _ _ hs hst.le ht (lt_min_iff.mp h).1
  have h₁ : dist (t-s) 0 < ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hst)]
    exact (lt_min_iff.mp (lt_min_iff.mp h).2).1
  have h₂ := (lt_min_iff.mp (lt_min_iff.mp hu).2).1
  have hp' : dist (t-s,(∫ r in s..t, ‖F r‖^2),U) (0,0,V) < ρ :=
    max_lt h₁ (max_lt hw h₂)
  obtain ⟨q,hq,hc,hb⟩ := hp hp' k (mem_univ _)
  have hb' := price_bound dom hν hf hs hst ht q ((Link.positive hst).mp hz) hc
  have hq' := (sq_lt_sq₀ dist_nonneg hh.le).mp (hb'.trans_lt hb)
  have hi : dist (curl Ω z) (curl Ω (V k)) < η :=
    (dist_triangle_right _ _ _).trans_lt ((add_lt_add hq' hq).trans_eq (add_halves η))
  have hh' := hr hi
  change dist (reconstruction dom.curl_bijective (curl Ω z))
    (reconstruction dom.curl_bijective (curl Ω (V k))) < ε at hh'
  rwa [reconstruction_curl,reconstruction_curl] at hh'

/-- The compact-set conclusion in Lemma A.1(iii), with both times
allowed to vary, and no positivity requirement on their difference. -/
theorem compact_idle (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (hf : MemLp F 2 τ) {B : Set (X Ω)} (hb : IsCompact B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s < δ →
      ∀ x ∈ B, ∀ z, Link ν F s t x z → dist z x < ε := by
  let _ := isCompact_iff_compactSpace.mp hb
  let V : C(B,X Ω) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨δ,hδ,h⟩ := uniform_idle dom hν hT hf V hε
  exact ⟨δ,hδ,fun s t hs hst ht hd x hx =>
    h _ _ hs hst ht hd V (by rwa [dist_self]) ⟨x,hx⟩⟩

theorem diagonal {I : Type*} {l : Filter I} {a b : I → ℝ} {x z : I → X Ω}
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hf : MemLp F 2 τ)
    (h : ∀ᶠ i in l, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T ∧ Link ν F (a i) (b i) (x i) (z i))
    (hd : Tendsto (fun i => b i - a i) l (𝓝 0)) (hx : Tendsto x l (𝓝 u)) :
    Tendsto z l (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := uniform_idle dom hν hT hf (ContinuousMap.const Unit u) hε
  filter_upwards [h,hd.eventually (gt_mem_nhds hδ),Metric.tendsto_nhds.mp hx _ hδ] with
    i hi hd hx
  exact he _ _ hi.1 hi.2.1 hi.2.2.1 hd (ContinuousMap.const Unit (x i))
    ((ContinuousMap.dist_lt_iff hδ).mpr (fun _ => hx)) () _ hi.2.2.2

end Planar.Interior.Multiple
