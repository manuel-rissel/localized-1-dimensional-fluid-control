module
public import SingleControl.InjectShort
public import SingleControl.ResetEvolutionCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short injections for a compact family of forces -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

variable {b r ε : ℝ} {D : Set (Reset.Drive Ω b)}

theorem force_tail (hb : 0 < b) (hd : IsCompact D) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r^2 < b ∧ ∀ F ∈ D, Cost (r^2) (fun t => F (b-r^2+t)) ε := by
  obtain ⟨d,h₁,h₂,h₃⟩ := Reset.compact_drive_tail hb hd he
  have h : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun r : ℝ => r^2) (𝓝 0) (𝓝 ((0:ℝ)^2)) :=
      (continuous_id.pow 2 : Continuous (fun r : ℝ => r^2)).tendsto _
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually (gt_mem_nhds h₁)] with r hr
  change r^2 < d at hr
  have h₄ := hr.trans_le h₂
  have ht : b-r^2+r^2 = b := sub_add_cancel _ _
  refine ⟨h₄,fun F hf => ⟨Reset.shift_mem (sub_nonneg.mpr h₄.le) (sq_nonneg _) ?_,?_⟩⟩
  · rw [ht]
    exact Lp.memLp _
  · rw [work,integral_Icc_eq_integral_Ioo,← Reset.cost,Reset.cost_shift _ _ (sq_nonneg _),
      ht,add_zero]
    have hm : MemLp ⇑F 2 (volume.restrict (Icc (b-d) b)) :=
      (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
        (Icc_subset_Icc_left (sub_nonneg.mpr h₂)))
    exact (Reset.cost_mono (Ioo_subset_Ioo (sub_le_sub_left hr.le _) le_rfl) hm).trans (h₃ F hf)

/-- Uniformity includes both the short time window in the compact force
and the tolerance for the incoming vorticity from the reset. -/
theorem compact_injection (dom : Domain Ω Γ) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hb : 0 < b) (hd : IsCompact D) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r^2 < b ∧ ∀ {x : Scalar Ω} {P : ℝ → Scalar Ω}
      {G : ℝ → H Ω} {f : ℝ → Plane → ℝ},
      WallPath 1 (r^2) 0 P G f → P 0 = 0 →
      Bounded dom (r^2) A P → Mixed (r^2) (B*Real.sqrt r) P →
      ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
      ∃ z H, Vorticity dom (r^2) x (fun t => F (b-r^2+t)) f z H ∧
        ∀ t ∈ Icc 0 (r^2), ‖z t-P t‖ < ε := by
  obtain ⟨C,_,hc⟩ := short_injection dom ha hB
  have h := tending_zero C
  filter_upwards [hc,force_tail hb hd (by positivity : 0 < min (1/4) (ε^2/8)),
    h.eventually (gt_mem_nhds (by positivity : 0 < ε^2/8))] with r hr hd' hr'
  refine ⟨hd'.1,?_⟩
  intro x P G f hp h₀ hu hm hx F hf
  obtain ⟨hi,hw⟩ := hd'.2 F hf
  obtain ⟨z,H,hz,ht⟩ := hr hp h₀ hu hm (le_min_iff.mp hx).1 hi (le_min_iff.mp hw).1
  refine ⟨z,H,hz,fun t ht' => ?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  change C*Real.sqrt r < ε^2/8 at hr'
  exact (ht t ht').trans_lt (by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (le_min_iff.mp hx).2 2,
      (le_min_iff.mp hw).2,hr',sq_nonneg ε])

end SingleControl.Injection
