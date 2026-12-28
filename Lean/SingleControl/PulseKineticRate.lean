module

public import SingleControl.PulseKineticBalance
public import Boundary.SkewTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The differential work bound

The extra drift and packet flux are kept linear in the norm of the
velocity. Their L¹ norms give a uniform estimate as the mesh shrinks.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 210000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T}

def expense (dom : Domain Ω Γ) (M : ℝ) (u : V Ω T) (F : Load Ω T)
    (p : ι → Slot) (R : ι → ℝ → H Ω) (t : ℝ) :=
  (2/δ dom 1)*‖F t‖^2 + (2/δ dom 1*M^2)*‖val Ω (u t)‖^2 +
    2*(‖pulseField p R t‖*‖val Ω (u t)‖)

theorem expense_nonneg (dom : Domain Ω Γ) (M : ℝ) (u : V Ω T) (F : Load Ω T)
    (p : ι → Slot) (R : ι → ℝ → H Ω) (t : ℝ) :
    0 ≤ expense dom M u F p R t := by
  have := δ_pos dom zero_lt_one
  unfold expense
  positivity

theorem expense_integrable (dom : Domain Ω Γ) (M : ℝ) (u : V Ω T) (F : Load Ω T)
    (hr : SquareField p R) : Integrable (expense dom M u F p R) (time T) := by
  have hv := (val Ω).comp_memLp' (Lp.memLp u)
  exact ((((Lp.memLp F).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul _).add
    ((hv.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul _)).add
    (((hr.mem T).norm.integrable_mul hv.norm).const_mul _)

private lemma young_rate {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    2*x*y ≤ d/2*y^2 + (2/d)*x^2 := by
  field_simp
  nlinarith [sq_nonneg (d*y-2*x)]

private theorem combine {f b e y z a v r m d : ℝ} (hd : 0 < d)
    (hf : f ≤ a*y) (hb : b ≤ m*y*v) (he : -e ≤ r*v) (hz : 2*d*y^2 ≤ 1*z^2) :
    2*((0-1*z^2-0+(f+b))-e) + z^2 ≤ 2/d*a^2 + 2/d*m^2*v^2 + 2*(r*v) := by
  linear_combination 2 * hf + 2 * hb + 2 * he + young_rate hd a y +
    young_rate hd (m*v) y + hz/2 + (sq_nonneg z)/2

private theorem dual_add_ae (F G : Load Ω T) :
    ∀ᵐ t ∂time T, ∀ z : X Ω, (F+G) t z = F t z + G t z := by
  filter_upwards [Lp.coeFn_add F G] with t ht
  intro z
  rw [ht]
  rfl

private theorem dual_eval (F : Load Ω T) (t : ℝ) (z : X Ω) :
    F t z ≤ ‖F t‖*‖z‖ := (le_abs_self _).trans ((F t).le_opNorm z)

private theorem flux_work (g : H Ω) (z : X Ω) :
    -⟪g,testGradient z⟫_ℝ ≤ ‖g‖ * ‖val Ω z‖ := by
  rw [← testGradient_norm]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private theorem flux_formula (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : V Ω T) (F : Load Ω T) (p : ι → Slot) (R : ι → ℝ → H Ω) (t : ℝ) :
    pulseRate (rhs l 1 u F) p R t (u t) =
      0-1*‖curl Ω (u t)‖^2-0+F t (u t)-⟪pulseField p R t,testGradient (u t)⟫_ℝ := by
  have h := velocityRHS_apply l 1 0 u t (u t)
  rw [Pi.zero_apply,inner_zero_right,l.convection_diagonal dom,real_inner_self_eq_norm_sq] at h
  exact congrArg (fun x : ℝ => x + F t (u t) - ⟪pulseField p R t,testGradient (u t)⟫_ℝ) h

private theorem combine_load (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : V Ω T) (F G : Load Ω T) (p : ι → Slot) (R : ι → ℝ → H Ω) (t : ℝ)
    (ht : (F+G) t (u t) = F t (u t) + G t (u t))
    (hh : G t (u t) ≤ M*‖u t‖*‖val Ω (u t)‖) :
    2 * pulseRate (rhs l 1 u (F+G)) p R t (u t) + ‖curl Ω (u t)‖^2 ≤
        expense dom M u F p R t := by
  have hf := dual_eval F t (u t)
  have he := flux_work (pulseField p R t) (u t)
  have hd := δ_pos dom zero_lt_one
  have hz := δ_le dom zero_lt_one (u t)
  have hra := flux_formula dom l u (F+G) p R t
  rw [ht] at hra
  exact (congrArg (fun x => 2*x + ‖curl Ω (u t)‖^2) hra).trans_le (combine hd hf hh he hz)

theorem rhs_expense (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hb : Bounded B M)
    (u : V Ω T) (F : Load Ω T) (p : ι → Slot) (R : ι → ℝ → H Ω) :
    ∀ᵐ t ∂time T,
      2 * pulseRate (rhs l 1 u (F+B u)) p R t (u t) + ‖curl Ω (u t)‖^2 ≤
        expense dom M u F p R t := by
  filter_upwards [dual_add_ae F (B u),hb u] with t ht hB
  exact combine_load dom l u F (B u) p R t (ht (u t)) ((le_abs_self _).trans (hB (u t)))

end SingleControl.Pulse.Cartesian
