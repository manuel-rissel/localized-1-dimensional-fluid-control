module
public import SingleControl.ConeTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first normal moment in a forward passage -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter SingleControl.Pulse SingleControl.Cone.Transition
open scoped Topology ContDiff

def moment (s : ℝ) := ∫ r in (0:ℝ)..s, ψ r ^ 2 * (P s - P r)
def layer (s f a z : ℝ) := a * profile (P s - z/f)

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem entry {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {f : ℝ} (hf : 0 < f) (a : ℝ) :
    (∫ z in (0:ℝ)..f*P s, z * layer s f a z) = f^2*a*moment s := by
  let H z := z * layer s f a z
  have hc : Continuous H :=
    continuous_id.mul (continuous_const.mul (profile_continuous.comp
      (continuous_const.sub (continuous_id.div_const _))))
  let G r := primitive H (f*(P s-P r))
  have hd (r) (hr : r ∈ Icc 0 s) :
      HasDerivAt G (-(f^2*a)*(ψ r^2*(P s-P r))) r := by
    have h := (primitive_deriv hc _).comp r (((P_deriv r).const_sub (P s)).const_mul f)
    have he : P s - f * (P s - P r) / f = P r := by field_simp; ring
    have ht : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans hs.2⟩
    convert! h using 1
    unfold H layer
    rw [he,profile_eval ht]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rwa [uIcc_of_le hs.1] at hr))
    ((continuous_const.mul ((smooth.continuous.pow 2).mul
      (continuous_const.sub P_continuous))).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [G,primitive,sub_self,mul_zero,intervalIntegral.integral_same,P_zero,sub_zero,
    zero_sub,neg_mul,neg_inj] at h
  exact h.symm

end SingleControl.Reversal
