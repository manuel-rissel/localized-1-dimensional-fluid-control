module
public import SingleControl.ResetEvolutionUniform

/-! # A common width for all exact reset experiments -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}

variable {R ε d : ℝ}

theorem ideal_threshold (dom : Domain Ω Γ) (hν : 0 < ν)
    (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    (hB : Poisson B) (hR : 0 ≤ R) (hε : 0 < ε) (hd : 0 < d) (hb : d ≤ b) :
    ∃ η > 0, ∀ δ ∈ Ioo 0 η, ∀ (q : Scalar Ω) (F : ℝ → H Ω),
      MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R → ν⁻¹ * cost F (b-d) b ≤ ε^2/2 →
      ∀ z G V, Mesh ν δ F q e B b z G V → ‖z b‖ < ε := by
  obtain ⟨C,hC,hc⟩ := flux_control dom hν hR
  let M := R/ν + ‖B‖^2 * R + C * (b + R/ν + R*ν)
  have hb' := hd.trans_le hb
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨η,hη,h⟩ := terminal_threshold dom.isOpen dom.bounded he hne hd hb hM hε
  refine ⟨η,hη,?_⟩
  intro δ hδ q F hf hq ht z G V H
  refine h δ hδ z G V (H.compare hδ.1 hB) ?_ ?_ ?_
  · refine (H.dissipation dom hν hδ.1 hB hf hq).trans ?_
    unfold M
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply H.deviation dom hν hδ.1 hB hf hq hC hc
    · unfold M
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_left (add_le_add_left
        (add_le_add_left (H.length hδ.1) _) _) hC).trans (le_add_of_nonneg_left (by positivity))
  · intro t htb
    have h₁ : t ∈ Ioc 0 b := ⟨lt_of_le_of_lt (sub_nonneg.mpr hb) htb.1,htb.2.le⟩
    refine (H.tail dom hν hδ.1 hf h₁).trans (add_le_add_right ?_ _)
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ ν⁻¹)).trans ht
    exact cost_mono (Ioo_subset_Ioo_left htb.1.le)
      (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left (sub_nonneg.mpr hb))))

theorem ideal_mesh (dom : Domain Ω Γ) (hν : 0 < ν)
    (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    (hB : Poisson B) (hR : 0 ≤ R) (hε : 0 < ε) (hd : 0 < d) (hb : d ≤ b) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (q : Scalar Ω) (F : ℝ → H Ω),
      MemLp F 2 (volume.restrict (Icc 0 b)) →
      ‖q‖^2 + ν⁻¹ * cost F 0 b ≤ R → ν⁻¹ * cost F (b-d) b ≤ ε^2/2 →
      (∃ z G V, Mesh ν (b/n) F q e B b z G V) ∧
      ∀ z G V, Mesh ν (b/n) F q e B b z G V → ‖z b‖ < ε := by
  obtain ⟨η,hη,h⟩ := ideal_threshold dom hν he hne hB hR hε hd hb
  have hb' := hd.trans_le hb
  have hlim : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds hη)] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  have hs := div_pos hb' hp
  refine ⟨hn,?_⟩
  intro q F hf hq ht
  refine ⟨?_,h _ ⟨hs,hn'⟩ q F hf hq ht⟩
  have heq : (n:ℝ) * (b/n) = b := mul_div_cancel₀ _ hp.ne'
  have h' := exists_mesh dom hν hs q e B hn (F := F) (by rwa [heq])
  rwa [heq] at h'

end SingleControl.Reset
