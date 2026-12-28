module
public import SingleControl.UniformReturnCost

/-! Uniform stability for bounded energy inputs on each time window. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

def factor (dom : Domain Ω Γ) (l K T M R : ℝ) :=
  Real.exp ((4*K^2/l) * (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 *
    budget l T M (R^2)))

theorem stability (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hab : Window T a b) (q : Parameters Ω l L R T)
    {x y z v : Solenoidal Ω} (hx : End q.ν a b q.F x z)
    (hy : End q.ν a b q.F y v) (hm : ‖x‖ ≤ M) :
    dist z v ^ 2 ≤ factor dom l K T M R * dist x y ^ 2 := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨r,hr⟩ := hy
  have hf := shift_force hab.1 hab.2.1.le hab.2.2 q.mem
  have hd := sub_nonneg.mpr hab.2.1.le
  have hn := hl.trans_le q.band.1
  obtain ⟨he,hc⟩ := part_cost q.mem hab
  have hb := curl_cost dom hl q.band.1 hd ((sub_le_self _ hab.1).trans hab.2.2)
    p hf hm (he.le.trans (hc.trans q.mass))
  have hi := (Free.integrated_reconstruction dom.curl_bijective p.energy).trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hs := r.stability p dom k hn hf _ (right_mem_Icc.mpr hd)
  have h₀ : 0 ≤ ∫ t in (0:ℝ)..(b-a), ‖curl Ω (r.w t - p.w t)‖^2 :=
    intervalIntegral.integral_nonneg hd (fun _ _ => sq_nonneg _)
  have hl' := (le_add_of_nonneg_right (mul_nonneg hn.le h₀)).trans hs
  rw [Pi.sub_apply,hp,hr,← dist_eq_norm_sub,← dist_eq_norm_sub,dist_comm v.val,
    dist_comm y.val,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hd,
    ← integral_Icc_eq_integral_Ioc] at hl'
  refine hl'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hl q.band.1) hi
    (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

theorem uniform (dom : Domain Ω Γ) (hl : 0 < l) (hab : Window T a b)
    (M ε : ℝ) (_hM : 0 < M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Parameters Ω l L R T, ∀ x y : Solenoidal Ω,
      ‖x‖ ≤ M → dist x y < δ →
      dist (idle dom hl a b q x) (idle dom hl a b q y) < ε := by
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  have hc : 0 < factor dom l K T M R := Real.exp_pos _
  refine ⟨Real.sqrt (ε^2 / factor dom l K T M R),by positivity,fun q x y hm hd => ?_⟩
  have he := stability dom k hl hab q (idle_end dom hl hab q x) (idle_end dom hl hab q y) hm
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine he.trans_lt ?_
  rw [mul_comm,← lt_div_iff₀ hc]
  exact (Real.lt_sqrt (dist_nonneg)).mp hd

end Bounded
end SingleControl.UniformReturn
