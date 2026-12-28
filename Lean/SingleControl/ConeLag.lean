module
public import SingleControl.ConeStability
public import SingleControl.ConeEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Bounds for a Picard step in the prescribed drift -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

variable {u z : V Ω T} {η : ℝ}

def cost (d : ℝ) (w v : V Ω T) (U W : ℝ → H Ω) (t : ℝ) : ℝ :=
  ‖U t - W t‖^2 + d * ∫ r in (0:ℝ)..t, ‖w r - v r‖^2

def diff (w v : V Ω T) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, ‖w r - v r‖^2

private theorem young' {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    2*x*y ≤ d*y^2 + (1/d)*x^2 := by
  field_simp
  nlinarith [sq_nonneg (d*y-x)]

theorem lag_power (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hB : Bounded B M) (hη : 0 < η) (w v u z : V Ω T) (F G : Load Ω T) :
    ∀ᵐ t ∂time T,
      2 * (rhs l ν w (F+B u) - rhs l ν v (G+B z)) t (w t - v t) +
        δ h ν * ‖w t - v t‖^2 ≤
      ((1 / δ h ν) * ‖(F-G) t‖^2 + η*‖u t - z t‖^2 +
        1/η*M^2 * ‖val Ω (w t - v t)‖^2) +
        4*K^2/ν * ‖v t‖^2 * ‖val Ω (w t - v t)‖^2 := by
  filter_upwards [Lp.coeFn_sub u z,Lp.coeFn_add F (B u),Lp.coeFn_add G (B z),
    Lp.coeFn_sub F G,Lp.coeFn_sub (B u) (B z),hB (u-z)] with t hw hF hG hd hb hbt
  let a := w t - v t
  have hp := h.difference_power l hν 0 w v t
  have he : ((F-G) t) a ≤ ‖(F-G) t‖ * ‖a‖ :=
    (le_abs_self _).trans (((F-G) t).le_opNorm a)
  have hh : B (u-z) t a ≤ M * ‖u t - z t‖ * ‖val Ω a‖ := by
    simpa only [hw,Pi.sub_apply] using (le_abs_self _).trans (hbt a)
  rw [B.map_sub,hb] at hh
  rw [hd] at he
  simp only [rhs,Pi.sub_apply,Pi.add_apply,hF,hG,hd,add_apply,sub_apply,a] at hp he hh ⊢
  have hy := young' (δ_pos h hν) ‖F t - G t‖ ‖a‖
  have hy' := young' hη (M*‖val Ω a‖) ‖u t - z t‖
  have hz := δ_le h hν a
  unfold a at hy hy' hz
  linear_combination hp + 2 * he + 2 * hh + hy + hy' + hz

end SingleControl.Cone.Rough
