module
public import SingleControl.ResetTime

/-! # Closing the time estimates for a reset mesh -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology
variable {Ω : Set Plane} {e : Scalar Ω} {b δ M ε d : ℝ}
    {z : ℝ → Scalar Ω} {G V : ℝ → H Ω}
local notation "J" => Ioo (0:ℝ) b
local notation "τ" => volume.restrict J

/-- Separate the first mesh interval from those starting at a constant. -/
theorem deviation_bound (hc : Comparison e b z G V) (hd : 0 < δ) (hs : δ ≤ b) (hM : 0 ≤ M)
    (hV : ∀ᵐ t ∂τ, ‖V t‖ ^ 2 ≤ if t < δ then M else δ*M) :
    (∫ t, ‖V t‖ ^ 2 ∂τ) ≤ δ * (M + b*M) := by
  let f := (Ioo (0:ℝ) δ).indicator (fun _ => M)
  have hi : Integrable f τ := (integrable_const M).indicator measurableSet_Ioo
  have hj : Integrable (fun _ => δ*M) τ := integrable_const _
  have h := integral_mono_ae hc.deviation (hi.add hj) (by
    filter_upwards [hV,ae_restrict_mem measurableSet_Ioo] with t ht hJ
    refine ht.trans ?_
    change _ ≤ f t + δ*M
    split_ifs with ht'
    · rw [show f t = M from indicator_of_mem (show t ∈ Ioo 0 δ from ⟨hJ.1,ht'⟩) _]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show f t = 0 from indicator_of_notMem (fun hx : t ∈ Ioo 0 δ => ht' hx.2) _]
      exact le_add_of_nonneg_left le_rfl)
  rw [integral_add' hi hj] at h
  have hs' : Ioo (0:ℝ) δ ⊆ J := Ioo_subset_Ioo le_rfl hs
  have h₀ : (∫ t, f t ∂τ) = δ*M := by
    unfold f
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset hs',
        setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hd.le,smul_eq_mul]
  have h₁ : (∫ _ : ℝ in J, δ*M) = b * (δ*M) := by
    rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left (hd.le.trans hs),smul_eq_mul]
  rw [h₀,h₁] at h
  exact h.trans_eq (by ring)

/-- Apply the energy inequality at a point of small norm in the final
interval. The forcing contribution over the whole final interval is E. -/
theorem last_interval {E : ℝ} (hc : Comparison e b z G V) (hd : 0 < d) (hdb : d ≤ b)
    (hE : ∀ t ∈ Ioo (b-d) b, ‖z b‖^2 ≤ ‖z t‖^2 + E) :
    ‖z b‖^2 ≤ d⁻¹ * (∫ t, ‖z t‖ ^ 2 ∂τ) + E := by
  have hs : Ioo (b-d) b ⊆ J := Ioo_subset_Ioo (sub_nonneg.mpr hdb) le_rfl
  have hn : b - (b-d) = d := by ring
  have hz : volume (Ioo (b-d) b) ≠ 0 := by
    rw [Real.volume_Ioo,hn,ENNReal.ofReal_ne_zero_iff]
    exact hd
  have hf : volume (Ioo (b-d) b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hi : IntegrableOn (fun t => ‖z t‖ ^ 2) J := hc.value
  obtain ⟨t,ht,he⟩ := exists_le_setAverage hz hf (hi.mono_set hs)
  rw [setAverage_eq,Real.volume_real_Ioo,hn,max_eq_left hd.le,smul_eq_mul] at he
  have ht' := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)
  exact (hE t ht).trans (add_le_add_left (he.trans
    (mul_le_mul_of_nonneg_left ht' (by positivity))) _)

/-- Uniform terminal estimate for the ideal averaging mesh. First choose
the final interval d by a uniform force bound. Only then is the acceptable
mesh width selected, independently of the trajectories. -/
theorem terminal_threshold (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : ℝ} (he : ∀ᵐ x ∂volume.restrict Ω, e x = a) (hne : e ≠ 0)
    (hd : 0 < d) (hdb : d ≤ b) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo (0:ℝ) η, ∀ z G V,
      Comparison e b z G V → (∫ t, ‖G t‖ ^ 2 ∂τ) ≤ M →
      (∀ᵐ t ∂τ, ‖V t‖ ^ 2 ≤ if t < δ then M else δ*M) →
      (∀ t ∈ Ioo (b-d) b, ‖z b‖^2 ≤ ‖z t‖^2 + ε^2/2) → ‖z b‖ < ε := by
  have hp : 0 < b := hd.trans_le hdb
  obtain ⟨σ,hσ,ht⟩ := small_time_mean (b := b) ho hb he hne hM
    (by positivity : 0 < d * (ε^2/2))
  let K := M + b*M + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min b (σ/K),lt_min hp (div_pos hσ hk),?_⟩
  intro δ hδ z G V hc hG hV hE
  have hi := deviation_bound hc hδ.1 (hδ.2.le.trans (min_le_left _ _)) hM hV
  have hi' : (∫ t, ‖V t‖^2 ∂τ) < σ := by
    have h := (lt_div_iff₀ hk).mp (hδ.2.trans_le (min_le_right _ _))
    refine hi.trans_lt (lt_of_le_of_lt ?_ h)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.1.le
  have hl := last_interval hc hd hdb hE
  have h₁ : d⁻¹ * (∫ t, ‖z t‖^2 ∂τ) < ε^2/2 :=
    (inv_mul_lt_iff₀ hd).mpr (ht z G V hc hG hi')
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)

end SingleControl.Reset
