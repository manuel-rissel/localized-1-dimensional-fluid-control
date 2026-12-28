module

public import SingleControl.PulseOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The displacement estimate on surviving points
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h : ℝ} {q : Plane → ℝ} {A Ω E D : Set Plane} {x z : Plane} {F : Plane → Plane}

private lemma shifted_square (hq : Continuous q) (hd : dist x z ≤ h) :
    (∫ y in cube h, (q (x-y)-q z)^2) ≤ osc q (2*h) z := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let G := fun y => (q (z-y)-q z)^2
  let g := (cube (2*h)).indicator G
  have hi : Integrable g := (integrable_indicator_iff (cube_compact _).measurableSet).mpr
    ((show Continuous G by unfold G; fun_prop).continuousOn.integrableOn_compact (cube_compact _))
  have he : (∫ y, g (y+(z-x))) = osc q (2*h) z := by
    rw [integral_add_right_eq_self]
    exact integral_indicator (cube_compact _).measurableSet
  rw [← he]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := cube h)
    (hi.comp_add_right (z-x)) ?_)
  · refine setIntegral_congr_fun (cube_compact h).measurableSet ?_
    intro y hy
    have hh : y+(z-x) ∈ cube (2*h) := by
      rw [cube_mem,two_mul]
      rw [dist_comm,dist_eq_norm] at hd
      exact (norm_add_le _ _).trans (add_le_add (cube_mem.mp hy) hd)
    unfold g G
    dsimp only
    rw [indicator_of_mem hh,show z-(y+(z-x)) = x-y by abel]
  · filter_upwards with y
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem local_square (hq : Continuous q) (hh : 0 < h) (hd : dist x z ≤ h) :
    (4*h^2)*(q z-q x)^2 ≤ 2*osc q h x + 2*osc q (2*h) z := by
  have hi (y : Plane) : IntegrableOn (fun t => (q (x-t)-q y)^2) (cube h) :=
    (show Continuous (fun t => (q (x-t)-q y)^2) by fun_prop).continuousOn.integrableOn_compact
      (cube_compact h)
  have hc : IntegrableOn (fun _ => (q z-q x)^2) (cube h) :=
    integrableOn_const (cube_compact _).measure_lt_top.ne
  have he := integral_mono hc (((hi x).const_mul 2).add ((hi z).const_mul 2))
    (fun y => by
      change _ ≤ 2*(q (x-y)-q x)^2 + 2*(q (x-y)-q z)^2
      nlinarith [sq_nonneg (2*q (x-y)-q x-q z)])
  change (∫ _ : Plane in cube h, (q z-q x)^2) ≤
    ∫ y in cube h, 2*(q (x-y)-q x)^2 + 2*(q (x-y)-q z)^2 at he
  rw [setIntegral_const,cube_volume hh,smul_eq_mul,
    integral_add ((hi x).const_mul 2) ((hi z).const_mul 2),integral_const_mul,integral_const_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (shifted_square hq hd) (by norm_num)))

theorem survivors (ha : IsCompact A) (hh : 0 < h)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω)
    (he : MeasurableSet E) (he' : E ⊆ A) (hd' : D ⊆ A)
    (hp : MeasurePreserving F (volume.restrict E) (volume.restrict D))
    (hd : ∀ x ∈ E, dist x (F x) ≤ h) :
    (∫ x in E, (q (F x)-q x)^2) ≤ 136*h^2*‖gradTest Ω q hq k‖^2 := by
  have hi := (osc_integrable hq.continuous ha h).mono_set he'
  have hj := (osc_integrable hq.continuous ha (2*h)).mono_set hd'
  have hk : IntegrableOn (fun x => osc q (2*h) (F x)) E :=
    (hp.integrable_comp hj.aestronglyMeasurable).mpr hj
  have h₁ : (∫ x in E, osc q h x) ≤ 16*h^4*‖gradTest Ω q hq k‖^2 :=
    (setIntegral_mono_set (osc_integrable hq.continuous ha h)
      (Eventually.of_forall fun _ => osc_nn _ _ _) (Eventually.of_forall fun _ => @he' _)).trans
      (osc_bound ha hh hq k hs)
  have h₂ : (∫ x in E, osc q (2*h) (F x)) ≤ 16*(2*h)^4*‖gradTest Ω q hq k‖^2 := by
    have hm : AEStronglyMeasurable (osc q (2*h)) (Measure.map F (volume.restrict E)) := by
      rw [hp.map_eq]
      exact hj.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]
    exact (setIntegral_mono_set (osc_integrable hq.continuous ha (2*h))
      (Eventually.of_forall fun _ => osc_nn _ _ _) (Eventually.of_forall fun _ => @hd' _)).trans
      (osc_bound ha (by positivity : 0 < 2*h) hq k hs)
  have h₃ := integral_mono_of_nonneg
    (f := fun x => 4*h^2*(q (F x)-q x)^2)
    (Eventually.of_forall fun x => by change 0 ≤ 4*h^2*(q (F x)-q x)^2; positivity)
    ((hi.const_mul 2).add (hk.const_mul 2))
    ((ae_restrict_mem he).mono (fun x hx => local_square hq.continuous hh (hd x hx)))
  change (∫ x in E, 4*h^2*(q (F x)-q x)^2) ≤
    ∫ x in E, 2*osc q h x + 2*osc q (2*h) (F x) at h₃
  rw [integral_const_mul,integral_add (hi.const_mul 2) (hk.const_mul 2),
    integral_const_mul,integral_const_mul] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*h^2)
  linarith

end SingleControl.Pulse.Cartesian.Motion
