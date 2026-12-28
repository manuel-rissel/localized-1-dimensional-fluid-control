module
public import SingleControl.ForceFloorMode
public import Boundary.Averaging

/-! # Concentration at an interior point and compact velocity reconstruction -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

local notation "μ" => volume.restrict Ω

theorem weak_support {U : ℕ → Set Plane} (hm : ∀ n, MeasurableSet (U n))
    (hlim : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ U n)
    {z : ℕ → Scalar Ω} (hn : ∀ n, ‖z n‖ = 1) (hs : ∀ n, ∀ᵐ x ∂μ, x ∉ U n → z n x = 0)
    (p : Scalar Ω →L[ℝ] ℝ) : Tendsto (fun n => p (z n)) atTop (𝓝 (p 0)) := by
  rw [map_zero]
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ (Scalar Ω)).surjective p
  let f (n : ℕ) := (U n).indicator (⇑v)
  have hf (n : ℕ) : MemLp (f n) 2 μ := (Lp.memLp v).indicator (hm n)
  let g n := (hf n).toLp (f n)
  have he (n : ℕ) : ⇑(g n) =ᵐ[μ] f n := (hf n).coeFn_toLp
  have hd : Tendsto (fun n => ∫ x, ‖f n x‖^2 ∂μ) atTop (𝓝 (∫ _ : Plane, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖v x‖^2)
    · exact fun n => (hf n).aestronglyMeasurable.norm.pow 2
    · exact (Lp.memLp v).integrable_norm_pow (by norm_num)
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
    · filter_upwards [hlim] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      simp [f,hn]
  rw [integral_zero] at hd
  have hg : Tendsto (fun n => ‖g n‖^2) atTop (𝓝 0) := by
    refine hd.congr fun n => ?_
    rw [Lp.norm_sq_eq_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [he n] with x hx using by rw [hx]
  have ht : Tendsto (fun n => ‖g n‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hg.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hi : ⟪v,z n⟫_ℝ = ⟪g n,z n⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hs n,he n] with x hx he
    by_cases h : x ∈ U n
    · rw [he,show f n x = v x from indicator_of_mem h _]
    · rw [hx h,inner_zero_right,inner_zero_right]
  rw [InnerProductSpace.toDual_apply_apply,hi]
  simpa only [hn,mul_one] using norm_inner_le_norm (𝕜 := ℝ) (g n) (z n)

theorem concentrated (dom : Domain Ω Γ) :
    ∃ w : ℕ → X Ω, (∀ n, ‖curl Ω (w n)‖ = 1) ∧
      (∀ n, ‖w n‖^2 = ‖val Ω (w n)‖^2 + 1) ∧
      (∀ p : Scalar Ω →L[ℝ] ℝ, Tendsto (fun n => p (curl Ω (w n))) atTop (𝓝 (p 0))) ∧
      Tendsto (fun n => val Ω (w n)) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := dom.nonempty
  let U (n : ℕ) := Metric.ball x (1 / (n + 1 : ℝ)) ∩ Ω
  have ho (n : ℕ) : IsOpen (U n) := Metric.isOpen_ball.inter dom.isOpen
  have hn (n : ℕ) : (U n).Nonempty := ⟨x,Metric.mem_ball_self (by positivity),hx⟩
  have hs (n : ℕ) : U n ⊆ Ω := inter_subset_right
  choose w hw hj hk using fun n => mode dom (ho n) (hn n) (hs n)
  have ht : ∀ᵐ y ∂μ, ∀ᶠ n in atTop, y ∉ U n := by
    have hy : ∀ᵐ y ∂μ, y ≠ x := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [hy] with y hy
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (dist_pos.mpr hy))
    filter_upwards [h] with n hn using fun hm => (not_lt_of_ge hn.le) (Metric.mem_ball.mp hm.1)
  have hweak := weak_support (fun n => (ho n).measurableSet) ht hw hk
  refine ⟨w,hw,hj,hweak,?_⟩
  have h := LocalizedBoundary.compact_reconstruction _ dom.compact_velocity
    (fun n => (hw n).le) hweak
  simpa only [map_zero,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    reconstruction_curl] using h

end SingleControl.ForceFloor
