module
public import SingleControl.CalibrationIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The full planar pairing up to quadratic error -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

variable (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)

theorem rapid (hδ : 0 < δ) (hρ : 0 < ρ) : exp (-(δ/ρ)) / ρ ≤ (3/δ)^3 * ρ^2 := by
  have h := pow_le_pow_left₀ (exp_pos (-(δ/3/ρ))).le
    (exp_le_ratio (show 0 < δ/3 by positivity) hρ) 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)* -(δ/3/ρ) = -(δ/ρ) by ring] at h
  exact (div_le_div_of_nonneg_right h hρ.le).trans_eq (by field_simp)

theorem core_bound (tube : Tube f A E δ) (hξ : Continuous ξ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ ℓ M S F, Moves A S F ℓ M →
      ∀ (ρ : ℝ) (χ : Plane → ℝ), (∀ x ∈ E, |χ x| ≤ envelope B*exp (-(δ/ρ))/ρ) →
      0 < ρ → ρ ≤ ℓ → |∫ x in E, pull S F ξ x * χ x| ≤ C*ℓ^2 := by
  obtain ⟨N,hN⟩ := tube.compact.exists_bound_of_continuousOn hξ.continuousOn
  let D := max 0 N * envelope B * (3/δ)^3
  have hδ := tube.depth
  have hn : 0 ≤ max 0 N := le_max_left _ _
  have he : 0 ≤ envelope B := by unfold envelope; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D*volume.real E,by positivity,fun ℓ M S F m ρ χ hχ hρ hs => ?_⟩
  rw [← Real.norm_eq_abs,mul_right_comm D]
  refine norm_setIntegral_le_of_norm_le_const tube.core.measure_lt_top ?_
  intro x hx
  have hi : ‖pull S F ξ x‖ ≤ max 0 N := by
    unfold pull
    by_cases hy : x ∈ S
    · rw [indicator_of_mem hy]
      exact (hN _ (interior_subset (m.stays hy))).trans (le_max_right _ _)
    rw [indicator_of_notMem hy,norm_zero]
    exact hn
  rw [norm_mul]
  have h := (rapid hδ hρ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ.le hs 2) (by positivity))
  refine (mul_le_mul hi (hχ x hx) (abs_nonneg _) hn).trans ?_
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h he) hn).trans_eq
    (by unfold D; ring)

include P

theorem Packet.quadratic (m : Moves A S F ℓ M) (hξ : Continuous ξ) (hκ : |f.k s| ≤ R)
    {N : ℝ} (hN : 0 ≤ N)
    (hh : ∀ d ≥ 0, |pull S F ξ (f.chart s d) + f.normal ξ s*projected f S F s d| ≤ N*(ℓ+d)^2) :
    |tested f S F W δ e ξ s + f.normal ξ s*moment f S F W δ e s| ≤
      32*(1+R)*N*columnConstant B K*ℓ^2 := by
  let H := fun d => pull S F ξ (f.chart s d) + f.normal ξ s*projected f S F s d
  have he := quadratic_integral (H := H) P.windows.width P.pos P.small P.tube.small hκ
    (P.column s).nn hN (P.column s).decay hh
  rw [tested,moment,← integral_const_mul,← integral_add (P.test_inner m hξ s)
    ((P.moment_inner m s).const_mul _)]
  convert he using 2
  refine setIntegral_congr_fun measurableSet_Ioo fun d _ => ?_
  unfold Frame.J Frame.pull H
  ring

theorem Packet.pairing_error (m : Moves A S F ℓ M) (hξ : ContDiff ℝ ∞ ξ)
    {N : ℝ} (hN : 0 ≤ N) (hκ : ∀ s, |f.k s| ≤ R)
    (hh : ∀ s d, 0 ≤ d →
      |pull S F ξ (f.chart s d) + f.normal ξ s*projected f S F s d| ≤ N*(ℓ+d)^2) :
    |(∫ s in Ico (0:ℝ) L, tested f S F W δ e ξ s) +
      (∫ s in Ico (0:ℝ) L, f.normal ξ s*moment f S F W δ e s)| ≤
      32*(1+R)*N*columnConstant B K*L*ℓ^2 := by
  let D := 32*(1+R)*N*columnConstant B K*ℓ^2
  have ht := P.tested_integrable m hξ.continuous
  have hc : Measurable (tested f S F W δ e ξ) := by
    have hj : Continuous (Function.uncurry f.J) := by unfold Function.uncurry Frame.J; fun_prop
    convert P.column_measured (G := fun s d => f.J s d * pull S F ξ (f.chart s d))
      (hj.measurable.mul ((m.measured hξ.continuous).comp f.cmap.measurable)) using 1
    funext s
    refine setIntegral_congr_fun measurableSet_Ioo fun d _ => (mul_assoc _ _ _).symm

  have hg : Continuous (f.normal ξ) :=
    ((hξ.continuous_fderiv (by simp)).comp f.cp).clm_apply f.cn
  have hd (s) : |tested f S F W δ e ξ s + f.normal ξ s*moment f S F W δ e s| ≤ D :=
    P.quadratic m hξ.continuous (hκ s) hN (hh s)
  have hb : IntegrableOn (fun s => tested f S F W δ e ξ s +
      f.normal ξ s*moment f S F W δ e s) (Ico (0:ℝ) L) :=
    IntegrableOn.of_bound (by simp)
      (hc.add (hg.measurable.mul (P.moment_measured m))).aestronglyMeasurable D
      (Eventually.of_forall hd)
  have hr : IntegrableOn (fun s => f.normal ξ s*moment f S F W δ e s) (Ico (0:ℝ) L) := by
    simpa only [Pi.sub_def,add_sub_cancel_left] using hb.sub ht
  rw [← integral_add ht hr,← Real.norm_eq_abs]
  have he : volume.real (Ico (0:ℝ) L) = L := by
    rw [Real.volume_real_Ico_of_le f.length.le,sub_zero]
  rw [mul_right_comm _ L]
  exact (norm_setIntegral_le_of_norm_le_const (by simp) (fun s _ => hd s)).trans_eq
    (congrArg (D * ·) he)

omit P in
theorem pairing (tube : Tube f A E δ) (hξ : ContDiff ℝ ∞ ξ)
    (hw : ∀ s, ξ (f.point s) = 0) (M : ℝ) (hB : 0 ≤ B) (K : ℝ) :
    ∃ C ≥ 0, ∀ {ι : Type} [Fintype ι] {θ ℓ ρ e : ℝ} {u : ι → ℝ} {a : ι → ℝ → ℝ}
      {b : ℝ → ℝ} {p : Preparation b} {Y : Plane → Plane} {W : Flow}
      {S : Set Plane} {F : Plane → Plane},
      Packet f A E δ Y p B K θ ℓ ρ e u a W → Moves A S F ℓ M →
      |(∫ x in interior A, pull S F ξ x * W e x) +
        (∫ s in Ico (0:ℝ) L, f.normal ξ s*moment f S F W δ e s)| ≤ C*ℓ^2 := by
  obtain ⟨C,hC,hc⟩ := core_bound tube hξ.continuous B hB
  obtain ⟨N,hN,hn⟩ := pulled_test tube hξ hw M
  obtain ⟨R,hR,hr⟩ := periodic_bound f.length f.smoothK.continuous f.periodK
  have hL := f.length
  have hv : 0 ≤ columnConstant B K := le_max_left _ _
  refine ⟨32*(1+R)*N*columnConstant B K*L+C,by positivity,?_⟩
  intro ι _ θ ℓ ρ e u a b p Y W S F P m
  have hp (x : Plane) (hx : x ∈ E) := P.tube.core_bound P.passive P.trace ⟨P.pos,P.small.trans_lt P.fine⟩
    hB P.windows.wall_bound P.boundary P.data P.smooth P.geom
    (t := e) ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩ hx
  rw [P.split m hξ.continuous,add_right_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (P.pairing_error m hξ hN hr (hn ℓ S F m))
    (hc ℓ M S F m ρ (W e) hp P.pos P.small))

end SingleControl.Calibration
