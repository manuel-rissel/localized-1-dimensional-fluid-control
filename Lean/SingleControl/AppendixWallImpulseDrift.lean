module
public import SingleControl.ConeVelocityDistance
public import SingleControl.PulseJump
public import SingleControl.PulseVariableGraph
public import SingleControl.PulseVariableTerminal
public import SingleControl.PulseCoast
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Strong time L² drift convergence against weakly converging auxiliary vorticities -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {Ω Γ : Set Plane} {K T C M N b : ℝ}
  {dom : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω} {w : V Ω T}
  {x' : ℕ → H Ω} {x : H Ω} {J : ℕ → ℝ → X Ω → ℝ}
  {F' D' : ℕ → Load Ω T} {F D : Load Ω T}
  {B' : ℕ → V Ω T →L[ℝ] Load Ω T} {B : V Ω T →L[ℝ] Load Ω T}
  {d : ℕ → Lp ℝ 2 (time T)}
  {f' : ℕ → Lp (H Ω) 2 (time T)} {f : Lp (H Ω) 2 (time T)}


private theorem cauchy_time {E : Type} [NormedAddCommGroup E] (a : Lp ℝ 2 (time T))
    (v : Lp E 2 (time T)) : (∫ r, ‖a r‖ * ‖v r‖ ∂time T) ≤ ‖a‖ * ‖v‖ := by
    have he := cauchy_abs (Lp.memLp a).norm (Lp.memLp v).norm
    rw [← Lp.norm_sq_eq_integral_norm_sq,← Lp.norm_sq_eq_integral_norm_sq,
      Real.sqrt_sq (norm_nonneg a),Real.sqrt_sq (norm_nonneg v)] at he
    simpa only [abs_norm] using he

private theorem cauchy_interval {E : Type} [NormedAddCommGroup E] {t : ℝ} (ht : t ∈ Icc 0 T)
    (a : Lp ℝ 2 (time T)) (v : Lp E 2 (time T)) (c : ℝ) (hc₀ : 0 ≤ c)
    {p q : ℝ → ℝ} (hp : MemLp p 2 (time T)) (hq : MemLp q 2 (time T))
    (h : ∀ᵐ r ∂time T, |p r - q r| ≤ c * (‖a r‖ * ‖v r‖)) :
    ‖(∫ r in (0:ℝ)..t, p r) - (∫ r in (0:ℝ)..t, q r)‖ ≤ c * (‖a‖ * ‖v‖) := by
  have hc := cauchy_time a v
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi : IntegrableOn (fun r => ‖a r‖ * ‖v r‖) (Icc 0 T) :=
    (Lp.memLp a).norm.integrable_mul (Lp.memLp v).norm
  have hj {L : ℝ → ℝ} (hL : MemLp L 2 (time T)) : IntegrableOn L (Ioc 0 t) :=
    IntegrableOn.mono_set (hL.integrable (by norm_num)) hsub
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← integral_sub (hj hp) (hj hq)]
  refine (norm_integral_le_of_norm_le ((hi.mono_set hsub).const_mul c) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with r hr
    rw [Real.norm_eq_abs]
    exact hr
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set hi (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ h => hsub h)).trans hc) hc₀


theorem drift_prefix_bound {t : ℝ} (z : X Ω) (ht : t ∈ Icc 0 T)
    {A : V Ω T →L[ℝ] Load Ω T} {a : Lp ℝ 2 (time T)}
    (ha : DriftDistance A B a) (v : V Ω T) :
    ‖(∫ r in (0:ℝ)..t, A v r z) - (∫ r in (0:ℝ)..t, B v r z)‖ ≤
      ‖curl Ω‖ * ‖val Ω z‖ * (‖a‖ * ‖v‖) := by
  refine cauchy_interval ht a v (‖curl Ω‖ * ‖val Ω z‖) (by positivity)
    (eval_memLp z (Lp.memLp (A v))) (eval_memLp z (Lp.memLp (B v))) ?_
  filter_upwards [ha v] with r hr
  exact (hr z).trans_eq (by ring)

end SingleControl.AppendixWall
