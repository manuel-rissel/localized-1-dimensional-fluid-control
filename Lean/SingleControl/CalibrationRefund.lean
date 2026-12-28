module
public import SingleControl.CalibrationTwoLimits
public import SingleControl.CalibrationClocked
public import SingleControl.SignedCompactGrid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform channels under the scalar compensation -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl

variable {A Γ : Set Plane} {s T a b C H₀ : ℝ}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {P : Type} [TopologicalSpace P] {α₀ : P → ℝ → ℝ} {U : P → Lp ℝ 2 (time T)}
  {I : Set ℝ}

theorem shift_ae (hu : ⇑u =ᵐ[time T] α) (hr : ⇑r =ᵐ[time T] β) (d : ℝ) :
    ⇑(u+d • r) =ᵐ[time T] α + d • β := by
  filter_upwards [hu,hr,Lp.coeFn_add u (d • r),Lp.coeFn_smul d r] with t ht he h₀ h₁
  rw [h₀,Pi.add_apply,h₁,Pi.smul_apply,ht,he,Pi.add_apply,Pi.smul_apply]

theorem shift_off (ha : 0 < a) (hab : a < b) (hb : b < s)
    (hs : tsupport α ⊆ Ioo a b) (d : ℝ) : ∀ t, s ≤ t → (α + d • Clock.refund a) t = 0 := by
  intro t ht
  have hv : α t = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (hb.le.trans ht).not_gt (hs h).2)
  have hw : Clock.refund a t = 0 :=
    (Clock.refund_null ha ((hab.trans hb).le.trans ht)).eq_of_nhds
  rw [Pi.add_apply,Pi.smul_apply,hv,hw,smul_zero,add_zero]

omit [TopologicalSpace P] in
theorem all_channels (dom : Domain (interior A) Γ) (hH : 0 ≤ H₀)
    (hY : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀) (hC : 0 ≤ C)
    (hc : ∀ k, Continuous (α₀ k)) (hu : ∀ k, ⇑(U k) =ᵐ[time T] α₀ k)
    (hm : ∀ k, ∀ t ∈ Icc 0 T, ‖α₀ k t‖ ≤ C) :
    ∃ B : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T, ∀ k, Channel Y (α₀ k) (U k) (B k) (C*H₀*‖curl (interior A)‖) := by
  have hs := fun k => channel_exists dom hH hC hY (hc k) (hu k) (hm k)
  exact ⟨fun k => (hs k).choose,fun k => (hs k).choose_spec⟩

theorem size_refund [CompactSpace P] (ha : Cone.Background T T I α₀) (a : ℝ) :
    ∃ M ≥ 0, (∀ k, ∀ t ∈ Icc 0 T, ‖α₀ k t‖ ≤ M) ∧
      ∀ d : ℝ, |d| ≤ 1 → ∀ k, ∀ t ∈ Icc 0 T, ‖(α₀ k + d • Clock.refund a) t‖ ≤ M := by
  obtain ⟨_,M,hM,hm⟩ := Signed.grid_budget ha
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (Clock.refund_smooth a).continuous.continuousOn
  refine ⟨M+|L|,by positivity,fun k t ht => (hm k t ht).trans
    (le_add_of_nonneg_right (abs_nonneg L)),?_⟩
  intro d hd k t ht
  rw [Pi.add_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add (hm k t ht) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans ((hL t ht).trans (le_abs_self _))

theorem channels_refund [CompactSpace P]
    (ha : Cone.Background T T I α₀) (hu : ∀ k, ⇑(U k) =ᵐ[time T] α₀ k)
    (hr : ⇑r =ᵐ[time T] Clock.refund a) (dom : Domain (interior A) Γ) (hH : 0 ≤ H₀)
    (hY : ∀ᵐ x ∂volume.restrict (interior A), ‖Y x‖ ≤ H₀) :
    ∃ C : ℝ,
      (∃ B : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T, ∀ k, Channel Y (α₀ k) (U k) (B k) C) ∧
      ∀ d : ℝ, |d| ≤ 1 → ∃ D : P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T,
        ∀ k, Channel Y (α₀ k + d • Clock.refund a) (U k + d • r) (D k) C := by
  have bounds := (size_refund ha a).choose_spec
  have hM := bounds.1
  have hm := bounds.2.1
  have hb := bounds.2.2
  have base := all_channels (α₀ := α₀) (U := U) dom hH hY hM
    (fun k => (ha.valid k).smooth.continuous) hu hm
  refine ⟨_,base,fun d hd => ?_⟩
  have hs := all_channels (α₀ := fun k => α₀ k + d • Clock.refund a) (U := fun k => U k + d • r)
    dom hH hY hM (fun k => (ha.valid k).smooth.continuous.add
      ((Clock.refund_smooth a).continuous.const_smul d)) (fun k => shift_ae (hu k) hr d) (hb d hd)
  exact hs

end SingleControl.Calibration
