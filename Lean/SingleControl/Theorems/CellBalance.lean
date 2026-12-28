module

public import SingleControl.Theorems.CellEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two separate entropy losses

The exponential tail makes the space-time integral finite before
multiplication by the squared parameter, including at zero drift.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cell
open Set MeasureTheory Real

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

/-- Absolute convergence permits the order of integration in the wall balance. -/
theorem entropy_heat_integrable (hb : Continuous b) :
    Integrable (fun p : ℝ × ℝ => exp (r * c.U p.1 p.2) * c.H p.1 p.2 ^ 2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have ht : Integrable (fun _ => exp (|r| * c.K) * c.C^2) (volume.restrict (Ioc (0:ℝ) 1)) :=
    integrable_const _
  refine (ht.mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
    ((c.weight_cont_of_continuous hb).mul (c.cont.pow 2)).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have hs := Ioc_subset_Icc_self hp.1
  have hz : 0 ≤ p.2 := hp.2.out.le
  have he : exp (-p.2) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hK : 0 ≤ c.K := add_nonneg c.nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) c.nonneg) c.nonneg)
  have hr : r * c.U p.1 p.2 ≤ |r| * c.K := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((c.U_bound hs hz).trans (mul_le_of_le_one_right hK he))
      (abs_nonneg _)
  have hv := (c.decay _ hs _ hz).1
  have hsq : c.H p.1 p.2 ^ 2 ≤ c.C^2 * exp (-p.2) := by
    rw [← sq_abs,sq,sq,mul_assoc c.C]
    exact mul_le_mul (hv.trans (mul_le_of_le_one_right c.nonneg he)) hv
      (abs_nonneg _) c.nonneg
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)),mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hr) hsq (sq_nonneg _) (exp_pos _).le

private theorem loss_integrable (hb : Continuous b) :
    Integrable (Function.uncurry c.loss)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  change Integrable (fun p : ℝ × ℝ => c.loss p.1 p.2) _
  simpa only [loss,mul_assoc] using
    (c.entropy_heat_integrable hb).const_mul (r^2)

private theorem remainder_eq (hr : r ≠ 0) :
    (fun z => exp (r*c.U 1 z) - 1 - r*c.U 1 z) =
      c.cost - fun z => ∫ t in Ioc (0:ℝ) 1, c.loss t z := by
  funext z
  simp only [Pi.sub_apply,cost,density,factor,hr,ite_false,
    intervalIntegral.integral_of_le zero_le_one]
  ring

theorem entropy_remainder_integrable (hb : Continuous b) :
    IntegrableOn (fun z => exp (r*c.U 1 z) - 1 - r*c.U 1 z) (Ioi (0:ℝ)) := by
  by_cases hr : r = 0
  · simp [hr]
  rw [c.remainder_eq hr]
  exact (c.entropy_of_continuous hb).1.sub (c.loss_integrable hb).integral_prod_right

/-- The full entropy identity, with the original input integral retained
and the space-time and terminal losses integrated separately. -/
theorem entropy_balance (hb : Continuous b) :
    r * c.moment = r * (∫ s in (0:ℝ)..1, b s)
      - r^2 * (∫ s in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), exp (r*c.U s z) * c.H s z ^ 2)
      - ∫ z in Ioi (0:ℝ), (exp (r*c.U 1 z) - 1 - r*c.U 1 z) := by
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨hi,he⟩ := c.entropy_of_continuous hb
  have hl := c.loss_integrable hb
  have hswap : (∫ z in Ioi (0:ℝ), ∫ t in Ioc (0:ℝ) 1, c.loss t z) =
      r^2 * (∫ s in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), exp (r*c.U s z) * c.H s z ^ 2) := by
    rw [← integral_integral_swap (f := c.loss) hl,intervalIntegral.integral_of_le zero_le_one]
    simp only [loss,mul_assoc,integral_const_mul]
  simp only [factor,hr,ite_false,primitive] at he
  have hj : IntegrableOn (fun z => ∫ t in Ioc (0:ℝ) 1, c.loss t z) (Ioi (0:ℝ)) :=
    hl.integral_prod_right
  rw [c.remainder_eq hr,integral_sub' hi hj,he,hswap]
  ring

end SingleControl.Pulse.Cell
