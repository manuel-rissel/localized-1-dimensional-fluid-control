module

public import SingleControl.PulseFluxTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nonlinear remainder during a physical slot

The two terms containing the passive packet have orders ρ^(1/4)
in L² for the extra flux and ρ^(5/4) in L¹ for the total remainder.
These are space L² norms integrated in time. The amplitude bound of
the old fluid enters linearly.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {A Γ : Set Plane} {ρ C e B M S : ℝ} {u : Flow}
  {dom : Domain (interior A) Γ} {P z : ℝ → Scalar (interior A)} {Y : ℝ → H (interior A)}

structure Bounds (dom : Domain (interior A) Γ) (P z : ℝ → Scalar (interior A))
    (Y : ℝ → H (interior A)) (ρ e S D : ℝ) : Prop where
  valid : ∀ᵐ t ∂(volume.restrict (times e ρ)), Valid dom (P t) (z t) (Y t)
  square : MemLp (fun t => extra dom (P t) (z t) (Y t)) 2 (volume.restrict (times e ρ))
  squareBound : √(∫ t, ‖extra dom (P t) (z t) (Y t)‖^2 ∂(volume.restrict (times e ρ))) ≤ D*(1+S)*√√ρ
  first : Integrable (fun t => residual dom (P t) (z t) (Y t)) (volume.restrict (times e ρ))
  firstBound : (∫ t, ‖residual dom (P t) (z t) (Y t)‖ ∂(volume.restrict (times e ρ))) ≤ D*(1+S)*ρ*√√ρ

private lemma small_powers (hρ : 0 < ρ) (hr : ρ ≤ 1) : ρ ≤ √√ρ := by
  have hh : ρ ≤ √ρ := (Real.le_sqrt hρ.le hρ.le).mpr (by nlinarith)
  have he : √ρ ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩
  exact hh.trans ((Real.le_sqrt (sqrt_nonneg _) (sqrt_nonneg _)).mpr (by nlinarith [sqrt_nonneg ρ]))

private lemma flux_bound (hp : TimePacket dom ρ C e P u) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ z : Scalar (interior A), IntegrableOn (fun x => ‖recover dom z x‖^4) (interior A) ∧
      √(∫ x in interior A, ‖recover dom z x‖^4) ≤ B * ‖z‖^2)
    (hM : 0 ≤ M) (hY : AEStronglyMeasurable Y (volume.restrict (times e ρ)))
    (hy : ∀ᵐ t ∂(volume.restrict (times e ρ)), ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M)
    (hS : 0 ≤ S) (hZ : AEStronglyMeasurable z (volume.restrict (times e ρ))) (hz : ∀ᵐ t ∂(volume.restrict (times e ρ)), ‖z t‖ ≤ S) :
    Bounds dom P z Y ρ e S (C + constant (interior A) B C M*C) := by
  have := finite_duration e ρ
  let K := constant (interior A) B C M
  have hK : 0 ≤ K := by unfold K constant; positivity
  let F := fun t => term (z t) (recover dom (P t))
  let G := fun t => extra dom (P t) (z t) (Y t)
  have he : ∀ᵐ t ∂(volume.restrict (times e ρ)), Valid dom (P t) (z t) (Y t) ∧ ‖F t‖ ≤ C*S ∧
      ‖G t‖ ≤ K*(1+S)*√(fourthSq A u t) := by
    filter_upwards [hy,hz,ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
    obtain ⟨hv,hf,hg⟩ := spatial (hp.physical t ht) (hp.fourth t ht) hB (hb (z t)) hM h₁
    have heq : (∫ x in interior A, |P t x|^4) = (∫ x in interior A, |u t x|^4) := by
      apply integral_congr_ae
      filter_upwards [hp.represents t ht] with x hx
      rw [hx]
    rw [heq] at hg
    exact ⟨hv,hf.trans (mul_le_mul_of_nonneg_left h₂ hC),
      hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right h₂ _) hK) (sqrt_nonneg _))⟩
  have hv := he.mono (fun _ ht => ht.1)
  have hP : AEStronglyMeasurable P (volume.restrict (times e ρ)) := hp.cont.aestronglyMeasurable measurableSet_Icc
  have hU := (recover dom).continuous.comp_aestronglyMeasurable hP
  have hV := (recover dom).continuous.comp_aestronglyMeasurable hZ
  have hF : AEStronglyMeasurable F (volume.restrict (times e ρ)) :=
    measurable hU hZ (hv.mono (fun _ ht => ht.old))
  have hG : AEStronglyMeasurable G (volume.restrict (times e ρ)) :=
    (measurable (hY.add hU) hP (hv.mono (fun _ ht => ht.wall))).add
      (measurable hV hP (hv.mono (fun _ ht => ht.nonlinear)))
  obtain ⟨hf,_,hf'⟩ := small_time hρ (mul_nonneg hC hS) hF (he.mono (fun _ ht => ht.2.1))
  obtain ⟨hg,hg'⟩ := squared_bound (B := K*(1+S)) (by positivity) hG hp.data.integrable
    (fun _ _ => sqrt_nonneg _) (he.mono (fun _ ht => ht.2.2))
  have hgb := hg'.trans (mul_le_mul_of_nonneg_left hp.data.timeNorm (by positivity))
  have hgi := first_bound hρ hg hgb
  have hf₁ := hf.integrable (by norm_num)
  have hg₁ := hg.integrable (by norm_num)
  refine ⟨hv,hg,hgb.trans ?_,hf₁.add hg₁,(sum_first hf₁ hg₁).trans
    ((add_le_add hf' hgi).trans ?_)⟩
  · change K*(1+S)*(C*√√ρ) ≤ (C+K*C)*(1+S)*√√ρ
    nlinarith [mul_nonneg (mul_nonneg hC (show 0 ≤ 1+S by positivity)) (sqrt_nonneg (√ρ))]
  · change ρ*(C*S*ρ)+ρ*(K*(1+S)*(C*√√ρ)) ≤ (C+K*C)*(1+S)*ρ*√√ρ
    have h₁ := mul_le_mul_of_nonneg_left (small_powers hρ hr)
      (show 0 ≤ ρ*C*S by positivity)
    nlinarith [mul_nonneg (mul_nonneg hC hρ.le) (sqrt_nonneg (√ρ))]

theorem nonlinear (dom : Domain (interior A) Γ) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ρ e : ℝ), 0 < ρ → ρ ≤ 1 →
      ∀ (P : ℝ → Scalar (interior A)) (u : Flow), TimePacket dom ρ C e P u →
      ∀ Y : ℝ → H (interior A), AEStronglyMeasurable Y (volume.restrict (times e ρ)) →
      (∀ᵐ t ∂(volume.restrict (times e ρ)), ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M) →
      ∀ S : ℝ, 0 ≤ S → ∀ z : ℝ → Scalar (interior A), AEStronglyMeasurable z (volume.restrict (times e ρ)) →
      (∀ᵐ t ∂(volume.restrict (times e ρ)), ‖z t‖ ≤ S) → Bounds dom P z Y ρ e S D := by
  obtain ⟨B,hB,hb⟩ := recover_fourth dom
  exact ⟨C+constant (interior A) B C M*C,by unfold constant; positivity,fun _ _ hρ hr _ _ hp _ hY hy _ hS _ hZ hz =>
    flux_bound hp hC hρ hr hB hb hM hY hy hS hZ hz⟩

end SingleControl.Pulse.Cartesian.Flux
