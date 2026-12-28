module
public import SingleControl.Theorems.CalibrationDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First-order bound in the mixed drift norm -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {Ω : Set Plane} {T a b η μ d A B P D F : ℝ}
  {Y X₀ : H Ω} {α ρ : ℝ → ℝ}

/-- The mixed norm is bounded by the time-L² norm of any spatially
uniform envelope. -/
theorem mixed_gap_le {M N : ℝ} {Z Z' : ℝ → H Ω}
    (hz : Velocity T M Z) (hz' : Velocity T N Z')
    {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω, ‖Z t x-Z' t x‖ ≤ R) :
    ‖hz.distanceProfile hz'‖ ≤ ‖(Lp.constL 2 (time T) ℝ : ℝ →L[ℝ] Lp ℝ 2 (time T))‖ * R := by
  let U : ℝ →L[ℝ] Lp ℝ 2 (time T) := Lp.constL 2 (time T) ℝ
  have hn : ‖U R‖ ≤ ‖U‖ * R := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hR] using U.le_opNorm R
  refine le_trans ?_ hn
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hg,hz.distanceProfile_ae hz',Lp.coeFn_const 2 (time T) R] with t ht hd hc
  have ht' : driftGap Z Z' t ≤ ENNReal.ofReal R := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ht,Lp.coeFn_sub (Z t) (Z' t)] with x hx he
    rw [he,Pi.sub_apply]
    exact hx
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'
  rw [ENNReal.toReal_ofReal hR] at hb
  change ‖hz.distanceProfile hz' t‖ ≤ ‖Lp.const 2 (time T) R t‖
  rw [hd,hc,Function.const_apply,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg hR]
  exact hb

private theorem scale_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : ‖x‖ ≤ A) (hd : |d| ≤ D*η) :
    ‖d • x‖ ≤ (D*η)*A := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hd hx (norm_nonneg _) ((abs_nonneg _).trans hd)

private theorem packet_bound {x y : Vec} {g p : ℝ}
    (hη : 0 ≤ η) (hA : ‖y‖ ≤ A) (hB : ‖x‖ ≤ B) (hP : |p| ≤ P)
    (hd : |d| ≤ D*η) (hμ : |μ| ≤ F*η) :
    ‖(g + d*p) • y + (η • x + μ • y) - g • y‖ ≤
      (D*P*A+B+F*A)*η := by
  have h₁ : |d*p| ≤ D*P*η := by
    rw [abs_mul]
    exact (mul_le_mul hd hP (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq (by ring)
  have h₂ := scale_bound hA h₁
  have h₃ := scale_bound hA hμ
  have h₄ : ‖η • x‖ ≤ η*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hB hη
  rw [add_smul,add_assoc,add_sub_cancel_left]
  exact ((norm_add_le _ _).trans (add_le_add h₂
    ((norm_add_le _ _).trans (add_le_add h₄ h₃)))).trans_eq (by ring)

theorem packetDrift_bound (a b : ℝ) (α : ℝ → ℝ)
    (hη : 0 ≤ η) (hA : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ A)
    (hB : ∀ᵐ x ∂volume.restrict Ω, ‖X₀ x‖ ≤ B) (hB₀ : 0 ≤ B)
    (hP : ∀ t ∈ Icc 0 T, |ρ t| ≤ P) (hd : |d| ≤ D*η) (hμ : |μ| ≤ F*η) :
    ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω,
      ‖packetDrift a b η μ (α + d • ρ) Y X₀ t x - (α t • Y) x‖ ≤ (D*P*A+B+F*A)*η := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let z := (Ioc a b).indicator (fun _ => η • X₀ + μ • Y) t
  let g := α t + d * ρ t
  change ∀ᵐ x ∂volume.restrict Ω, ‖(g • Y + z) x - (α t • Y) x‖ ≤ _
  filter_upwards [hA,hB,Lp.coeFn_add (g • Y) z,Lp.coeFn_smul g Y,Lp.coeFn_smul (α t) Y,
    Lp.coeFn_add (η • X₀) (μ • Y),Lp.coeFn_smul η X₀,Lp.coeFn_smul μ Y,
    Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hy hx ha hg hα hz hu hv h₀
  rw [ha,Pi.add_apply,hg,hα,Pi.smul_apply,Pi.smul_apply]
  by_cases h : t ∈ Ioc a b
  · rw [show z = _ from indicator_of_mem h _,hz,Pi.add_apply,hu,hv,Pi.smul_apply,Pi.smul_apply]
    exact packet_bound hη hy hx (hP t ht) hd hμ
  rw [show z = 0 from indicator_of_notMem h _,h₀]
  have hμ₀ : |(0:ℝ)| ≤ F*η := by rw [abs_zero]; exact (abs_nonneg _).trans hμ
  simpa only [smul_zero,zero_smul,Pi.zero_apply,add_zero,g] using
    (packet_bound (g := α t) hη hy ((norm_zero (E := Vec)).trans_le hB₀) (hP t ht) hd hμ₀)

end SingleControl.Calibration
