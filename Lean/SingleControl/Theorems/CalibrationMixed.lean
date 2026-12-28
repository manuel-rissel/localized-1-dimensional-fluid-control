module
public import SingleControl.Theorems.CalibrationDriftRate
import Mathlib.Tactic.Positivity

/-! # Common bound and mixed-norm stability for the physical drift -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {Ω : Set Plane} {T a b η μ d A P D F : ℝ}
  {Y X₀ : H Ω} {α ρ : ℝ → ℝ}

theorem time_bound {T : ℝ} (h : Continuous α) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, |α t| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun t ht => (hC t ht).trans (le_max_left _ _)⟩

private theorem base_velocity {M : ℝ} (hα : Continuous α) (ha : ∀ t ∈ Icc 0 T, |α t| ≤ P)
    (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ A) (hM : P*A ≤ M) :
    Velocity T M (fun t => α t • Y) := by
  refine ⟨(hα.smul continuous_const).aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hY,Lp.coeFn_smul (α t) Y] with x hx he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (ha _ ht) hx (norm_nonneg _) ((abs_nonneg _).trans (ha _ ht))).trans hM

private theorem near_velocity {M R : ℝ} {Z Z' : ℝ → H Ω}
    (hz : Velocity T M Z) (hz' : AEStronglyMeasurable Z' (time T))
    (hg : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω, ‖Z' t x-Z t x‖ ≤ R) :
    Velocity T (M+R) Z' := by
  refine ⟨hz',?_⟩
  filter_upwards [hz.bound,hg] with t ht hg'
  filter_upwards [ht,hg'] with x hx h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h hx).trans_eq (add_comm _ _))

private theorem packet_measured (T a b η μ : ℝ) (Y X₀ : H Ω) (h : Continuous α) :
    AEStronglyMeasurable (packetDrift a b η μ α Y X₀) (time T) :=
  (h.smul continuous_const).aestronglyMeasurable.add
    (aestronglyMeasurable_const.indicator measurableSet_Ioc)

/-- One spatial bound for all sufficiently small angles and an entire ball of background coefficients. The right hand
side is the actual L² norm of the spatial essential supremum. -/
theorem packet_uniform_mixed (T a b : ℝ) (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ A)
    (hX : ∀ᵐ x ∂volume.restrict Ω, ‖X₀ x‖ ≤ P) (hA : 0 ≤ A) (hP : 0 ≤ P)
    {S : ℝ} (hS : 0 ≤ S) (hρ : Continuous ρ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ M ≥ 0, ∃ C ≥ 0, ∀ {α : ℝ → ℝ}, Continuous α → (∀ t ∈ Icc 0 T, |α t| ≤ S) →
      ∃ h₀ : Velocity T M (fun t => α t • Y),
      ∀ {η μ d : ℝ}, η ∈ Icc (0:ℝ) 1 → |d| ≤ D*η → |μ| ≤ F*η →
      ∃ h₁ : Velocity T M (packetDrift a b η μ (α + d • ρ) Y X₀),
        ‖h₁.distanceProfile h₀‖ ≤ C * η := by
  obtain ⟨R,hR,hr⟩ := time_bound (T := T) hρ
  let K := D*R*A+P+F*A
  have hK : 0 ≤ K := by unfold K; positivity
  let U : ℝ →L[ℝ] Lp ℝ 2 (time T) := Lp.constL 2 (time T) ℝ
  refine ⟨S*A+K,by positivity,‖U‖ * K,by positivity,?_⟩
  intro α hα hs
  have h₀ := base_velocity hα hs hY (le_add_of_nonneg_right hK)
  refine ⟨h₀,?_⟩
  intro η μ d hη hd hμ
  have hg := packetDrift_bound a b α hη.1 hY hX hP hr hd hμ
  have h₁ := near_velocity (base_velocity hα hs hY le_rfl)
    (packet_measured T a b η μ Y X₀ (hα.add (hρ.const_smul d)))
    (R := K) (hg.mono fun _ ht => ht.mono fun _ hx =>
      hx.trans (mul_le_of_le_one_right hK hη.2))
  exact ⟨h₁,(mixed_gap_le h₁ h₀ (mul_nonneg hK hη.1) hg).trans_eq (mul_assoc ‖U‖ K η).symm⟩

/-- One spatial bound for all sufficiently small angles. The right hand
side is the actual L² norm of the spatial essential supremum. -/
theorem packet_mixed (T a b : ℝ) (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ A)
    (hX : ∀ᵐ x ∂volume.restrict Ω, ‖X₀ x‖ ≤ P) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hα : Continuous α) (hρ : Continuous ρ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ M ≥ 0, ∃ C ≥ 0, ∃ h₀ : Velocity T M (fun t => α t • Y),
      ∀ {η μ d : ℝ}, η ∈ Icc (0:ℝ) 1 → |d| ≤ D*η → |μ| ≤ F*η →
      ∃ h₁ : Velocity T M (packetDrift a b η μ (α + d • ρ) Y X₀),
        ‖h₁.distanceProfile h₀‖ ≤ C * η := by
  obtain ⟨S,hS,hs⟩ := time_bound (T := T) hα
  obtain ⟨M,hM,C,hC,h⟩ := packet_uniform_mixed T a b hY hX hA hP hS hρ hD hF
  exact ⟨M,hM,C,hC,h hα hs⟩

end SingleControl.Calibration
