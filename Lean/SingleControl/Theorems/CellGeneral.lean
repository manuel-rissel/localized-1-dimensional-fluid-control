module

public import SingleControl.Theorems.CellEntropy
public import SingleControl.Theorems.CellScaling
public import SingleControl.PulseMoving
public import SingleControl.PulseSign

/-! # General wall pulses before the cancellation assumption -/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cell
open Set MeasureTheory

variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

/-- Only the return of the moving endpoint needs the integral to vanish. -/
theorem moving_data_general :
    (∀ x : ℝ, 0 ≤ x → c.moving 0 x = 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, c.moving t (wallPosition b r t) = b t) ∧
    (primitive b 1 = 0 → wallPosition b r 1 = 0 ∧ c.moving 1 = c.H 1) := by
  refine ⟨fun x hx => ?_,fun t ht => ?_,fun h => ?_⟩
  · rw [moving,wallPosition,primitive,intervalIntegral.integral_same,mul_zero,sub_zero,c.init x hx]
  · rw [moving,sub_self,c.wall t ht]
  · have hw : wallPosition b r 1 = 0 := by rw [wallPosition,h,mul_zero]
    exact ⟨hw,funext fun x => by rw [moving,hw,sub_zero]⟩

/-- Drift cancellation in the moving coordinate, on the open half-line. -/
theorem moving_heat_of_continuous (hf : Continuous b) {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : wallPosition b r t < x) :
    HasDerivAt (c.moving t) (c.movingZ t x) x ∧
    ∃ v : ℝ, HasDerivAt (fun s => c.moving s x) v t ∧ HasDerivAt (c.movingZ t) v x := by
  have hp : HasDerivAt (primitive b) (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have ht' := Ioo_subset_Icc_self ht
  have hg := (hp.const_mul r).const_sub x
  have hpath := c.path ht hg (sub_pos.mpr hx)
  have hd := (hasDerivAt_id' x).sub_const (wallPosition b r t)
  refine ⟨?_,_,hpath,?_⟩
  · simpa [moving,movingZ] using! (c.space t ht' _ (sub_pos.mpr hx)).comp x hd
  · have h₁ := (c.pde t ht' _ (sub_pos.mpr hx)).comp x hd
    rw [mul_one] at h₁
    change HasDerivAt (c.movingZ t) (c.Ht t (x-wallPosition b r t) +
      c.Hz t (x-wallPosition b r t) * -(r*b t)) x
    rw [mul_neg,← sub_eq_add_neg,mul_comm (c.Hz t _)]
    exact h₁

end SingleControl.Pulse.Cell

namespace SingleControl.AppendixWall
open Set Pulse
open scoped ContDiff

/-- A.5 for any smooth compact pulse. A single family of bounded solutions
has smooth moments, the centred sign rule, and estimates of every order
on bounded drift intervals. -/
theorem cell_sign_general {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 1) :
    ∃ c : ∀ r, Cell b r,
    (∀ r (d : BoundedCell b r), ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      d.H t z = (c r).H t z) ∧
    ContDiff ℝ ∞ (fun r => (c r).moment) ∧
    (c 0).moment = primitive b 1 ∧
    (b ≠ 0 → ∀ r : ℝ, r ≠ 0 → r * ((c r).moment - primitive b 1) < 0) ∧
    (b = 0 → ∀ r, (c r).moment = 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      ContDiff ℝ ∞ (fun r => (c r).H t z) ∧
      ContDiff ℝ ∞ (fun r => (c r).Hz t z)) ∧
    (∀ n : ℕ, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |iteratedDeriv n (fun q => (c q).H t z) r| ≤ C * Real.exp (-z) ∧
      |iteratedDeriv n (fun q => (c q).Hz t z) r| ≤ C * Real.exp (-z)) := by
  choose c hc using Cell.exists_bounded_unique hb hs
  refine ⟨c,hc,Cell.smooth_moment c hb,(c 0).moment_at_zero hb.continuous,
    fun hn r hr => (c r).moment_centered_sign hb.continuous hs hn hr,?_,
    fun t ht z hz => Cell.smooth_parameter c hb ht hz,
    fun n _ hR => Cell.parameter_derivatives c hb n hR⟩
  intro h r
  subst b
  exact (c r).zero_moment

end SingleControl.AppendixWall
