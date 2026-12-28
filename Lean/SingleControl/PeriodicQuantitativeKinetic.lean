module
public import SingleControl.PeriodicQuantitativeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Kinetic comparison and viscosity change at order zero -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open ControlFoundations.ForcedEnergyEstimate
open ControlFoundations.Registry (period period_pos)
open PhysicalDriftLipschitz (stokes)
open PhysicalControlReachability (rhs)
open PhysicalEnergyEvolution

theorem zero_norm (u : SmoothField) : ‖(realize 0 u).val‖ = ‖realize 0 u‖ :=
  (SobolevScale.norm_eq_underlying_of_order_zero (Nat.cast_zero) _).symm

def baseRate (ν μ : ℝ) (u v f g : SmoothField) :=
  2 * (inner ℂ (rhs 0 ν u f - rhs 0 μ v g).val (realize 0 (u-v)).val).re

theorem base_derivative (u : Reference ν T) (v : Reference μ T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => size 0 (u.state s - v.state s))
      (baseRate ν μ (u.state t) (v.state t) (field u.force t) (field v.force t)) t := by
  have hd : HasDerivAt (fun s => realize 0 (u.state s - v.state s))
      (rhs 0 ν (u.state t) (field u.force t) - rhs 0 μ (v.state t) (field v.force t)) t := by
    simpa only [map_sub,Pi.sub_def] using (u.hasDerivAt 0 t ht).sub (v.hasDerivAt 0 t ht)
  have he := norm_sq_hasDerivAt (((TorusSobolev.inclusion ((0:ℕ):ℝ)
    (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd)
  unfold size
  simp only [← zero_norm]
  exact he

theorem base_discrepancy (ν μ : ℝ) (u v f g : SmoothField) :
    baseRate ν μ u v f g = baseRate ν ν u v f g +
      2 * (μ-ν) * (inner ℂ (stokes 0 v).val (realize 0 (u-v)).val).re := by
  have he : rhs 0 ν u f - rhs 0 μ v g =
      (rhs 0 ν u f - rhs 0 ν v g) + (μ-ν) • stokes 0 v := by
    change _ - (TorusSobolev.projection _ (realize 0 g) - μ • stokes 0 v - _) =
      (_ - (TorusSobolev.projection _ (realize 0 g) - ν • stokes 0 v - _)) + _
    rw [sub_smul]
    abel
  unfold baseRate
  rw [he]
  change 2 * (inner ℂ ((rhs 0 ν u f - rhs 0 ν v g).val + (μ-ν) • (stokes 0 v).val)
    (realize 0 (u-v)).val).re = _
  erw [inner_add_left,Complex.add_re,complex_real_inner_smul_left]
  ring

def visc := 2 * period * (2 * period)

theorem viscous_term (u v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence v p = 0) :
    |(inner ℂ (stokes 0 v).val (realize 0 (u-v)).val).re| ≤
      visc * ‖realize 1 v‖ * ‖realize 1 (u-v)‖ := by
  have he : inner ℂ (stokes 0 v).val (realize 0 (u-v)).val =
      inner ℂ (WeakTorus.curl (WeakTorus.smooth v))
        (WeakTorus.curl (WeakTorus.smooth (u-v))) := WeakTorus.stokes_curl _ _ hv
  rw [he]
  refine (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans ?_
  have h := mul_le_mul (WeakTorus.curl_bound (WeakTorus.smooth v))
    (WeakTorus.curl_bound (WeakTorus.smooth (u-v))) (norm_nonneg _) (by positivity)
  rw [WeakTorus.smooth_norm,WeakTorus.smooth_norm] at h
  refine h.trans (le_of_eq ?_)
  unfold visc
  ring

private theorem absorb {a c y z δ : ℝ} (hl : 0 < l) (ha : |a| ≤ c*y*z) :
    2*δ*a ≤ l/6 * z^2 + (6 * c^2/l) * δ^2 * y^2 := by
  have he : δ*a ≤ |δ| * (c*y*z) := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg δ))
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add,← mul_assoc l _ (y^2),← mul_assoc l _ (δ^2),mul_div_cancel₀ _ hl.ne']
  have hs := sq_nonneg (l*z - 6*|δ| * c*y)
  nlinarith only [hs,mul_le_mul_of_nonneg_left he hl.le,
    congrArg (fun t : ℝ => t*c^2*y^2) (sq_abs δ)]

theorem kinetic_bound (hl : 0 < l) (hν : ν ∈ Icc l L)
    (μ : ℝ) (u v f g : SmoothField)
    (hu : ∀ p, PhysicalStress.divergence u p = 0)
    (hv : ∀ p, PhysicalStress.divergence v p = 0) :
    baseRate ν μ u v f g + l / 6 * gap 1 u v ≤
      (1 + 2 * L + rate l * weight 0 u v) * size 0 (u-v) +
        (gap 0 f g + (6 * visc^2 / l) * (ν-μ)^2 * weight 0 u v) := by
  have hd := energy_derivative_bound (hl.trans_le hν.1) u v f g hu hv
  rw [zero_norm (u-v),zero_norm (f-g)] at hd
  have hg := absorb (δ := μ-ν) hl (viscous_term u v hv)
  rw [sub_sq_comm μ ν] at hg
  have hr : rate ν ≤ rate l := by
    have hc := LadyzhenskayaEnergyComparison.constant_nonneg
    unfold rate
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (half_pos hl) (by linarith [hν.1])) zero_le_two
  have hm : ‖realize 1 v‖^2 ≤ weight 0 u v := le_add_of_nonneg_left (sq_nonneg _)
  have hA : 1 + 2*ν + rate ν * ‖realize 1 v‖ ^ 2 ≤ 1 + 2*L + rate l * weight 0 u v :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hν.2 zero_le_two))
      (mul_le_mul hr hm (sq_nonneg _) (rate_nonneg hl))
  have hB := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (6*visc^2/l)*(ν-μ)^2)
  rw [base_discrepancy,gap_eq,gap_eq]
  unfold baseRate size
  linarith only [hd,hg,hB,mul_le_mul_of_nonneg_right hA (sq_nonneg ‖realize 0 (u-v)‖),
    mul_le_mul_of_nonneg_right hν.1 (sq_nonneg ‖realize 1 (u-v)‖)]

def kinetic (hl : 0 < l) (hL : 0 < L) : Comparison 0 l L where
  d := l/6
  a := 1 + 2*L
  c := rate l
  r := 1
  q := 6 * visc^2/l
  k := 1
  p := 1
  hd := by positivity
  ha := by positivity
  hc := rate_nonneg hl
  hr := zero_le_one
  hq := by positivity
  hk := zero_le_one
  hp := zero_le_one
  E := size 0
  nonneg := fun _ => sq_nonneg _
  lower := fun _ => by rw [one_mul]
  upper := fun _ => by rw [one_mul]
  law := by
    intro ν μ T hν _ u v t ht
    refine ⟨_,base_derivative u v ht,?_⟩
    rw [one_mul]
    exact kinetic_bound hl hν μ _ _ _ _ (u.divergence t ht) (v.divergence t ht)

end SingleControl.PeriodicQuantitative
