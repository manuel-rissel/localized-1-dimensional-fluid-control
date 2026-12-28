module

public import Planar.FreeControl.Difference

/-! # Stability with simultaneous changes of initial data, source and drift -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

theorem Reduced.estimate (q : Reduced dom ν T P G y₀ y V)
    (hν : 0 < ν) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ → Scalar Ω →L[ℝ] H Ω} {F : ℝ → H Ω} {z₀ : Scalar Ω}
        {z : ℝ → Scalar Ω} {W : ℝ → H Ω},
      Reduced dom ν T L F z₀ z W →
      (∀ t ∈ Icc 0 T, ‖L t‖ ≤ M) → MemLp (residual F G L P y) 2 τ →
      ∀ t ∈ Icc 0 T, ‖z t-y t‖^2 + ν * (∫ r in Icc 0 t, ‖W r-V r‖^2) ≤
        C * (‖z₀-y₀‖^2 + (3*ν⁻¹) * ∫ r in Icc 0 T, ‖residual F G L P y r‖^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let a (r : ℝ) := (3*ν⁻¹)*(M^2 + cost dom K * scalarFour (y r)^2)
  have ha : IntegrableOn a (Icc 0 T) :=
    ((integrable_const (M^2)).add ((q.path.four.integrable (by norm_num)).const_mul
      (cost dom K))).const_mul _
  have h₁ : ∀ r, 0 ≤ a r := by
    have hk := l.nonneg
    intro r
    unfold a cost
    positivity
  refine ⟨_,Real.exp_pos (∫ r in (0:ℝ)..T, a r),?_⟩
  intro L F z₀ z W p hL hR t ht
  let f (r : ℝ) := (3*ν⁻¹)*‖residual F G L P y r‖^2
  have hf : IntegrableOn f (Icc 0 T) := (hR.integrable_norm_pow (by norm_num)).const_mul _
  have h₂ : ∀ r, 0 ≤ f r := fun r => by unfold f; positivity
  have h := (p.path.sub q.path).estimate hν ha h₁ hf h₂ (by
    filter_upwards [p.path.gradient,q.path.gradient,ae_restrict_mem measurableSet_Icc]
      with r hr hq ht'
    exact difference_power dom l hν (hL r ht') hr hq) ht
  simp only [Pi.sub_apply,p.initial,q.initial,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le (ht.1.trans ht.2),← integral_Icc_eq_integral_Ioc,
    f,integral_const_mul] at h
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),← integral_Icc_eq_integral_Ioc]
  exact h

theorem zero_difference (hν : 0 < ν) (hT : 0 ≤ T)
    (hd : MemLp (W-V) 2 τ)
    (h : ∀ t ∈ Icc 0 T, ‖z t-y t‖^2 + ν * (∫ r in Icc 0 t, ‖W r-V r‖^2) ≤ 0) :
    EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V := by
  constructor
  · intro t ht
    have hi : 0 ≤ ∫ r in Icc (0:ℝ) t, ‖W r-V r‖^2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hb := (le_add_of_nonneg_right (mul_nonneg hν.le hi)).trans (h t ht)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hb (sq_nonneg _))))
  have hi : Integrable (fun r => ‖W r-V r‖^2) τ := hd.integrable_norm_pow (by norm_num)
  have he : (∫ r in Icc 0 T, ‖W r-V r‖^2) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    apply nonpos_of_mul_nonpos_right _ hν
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h T (right_mem_Icc.mpr hT))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg _) hi).mp he] with r hr
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))

theorem Reduced.unique (p : Reduced dom ν T L F z₀ z W)
    (q : Reduced dom ν T L F z₀ y V) (hν : 0 < ν) (hT : 0 ≤ T)
    (hl : ContinuousOn L (Icc 0 T)) :
    EqOn z y (Icc 0 T) ∧ W =ᵐ[τ] V := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  obtain ⟨C,_,hC⟩ := q.estimate hν M
  have he : residual F F L L y = 0 := by ext t; simp [residual]
  have hm : MemLp (residual F F L L y) 2 τ := by rw [he]; exact MemLp.zero
  refine zero_difference hν hT (p.path.dissipation.sub q.path.dissipation) ?_
  intro t ht
  simpa [he] using hC p hM hm t ht

end Planar.FreeControl
