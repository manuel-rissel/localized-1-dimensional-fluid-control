module
public import Boundary.ModeConstruction

/-!
# Strong convergence of the quadratic stress in time

Split the stress difference into two products, each with one velocity
difference. Cauchy–Schwarz first bounds the time integral of each
product by the geometric mean of the integrated interpolation bounds.
A second application bounds these integrals by the L² norms of velocity
and curl. In particular, the velocity difference contributes a factor
tending to zero even when the curls are only bounded.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.VelocityInterpolation
open Spatial MeasureTheory Filter
open scoped Topology

variable {Ω : Set Plane} {μ : Measure ℝ} {K E M : ℝ}

private theorem cauchy {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf' : ∀ t, 0 ≤ f t) (hg' : ∀ t, 0 ≤ g t) :
    (∫ t, f t * g t ∂μ) ≤ √(∫ t, (f t)^2 ∂μ) * √(∫ t, (g t)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (Eventually.of_forall hf') (Eventually.of_forall hg')
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simpa [Real.rpow_two,one_div,Real.sqrt_eq_rpow] using h

private def scale (K : ℝ) (u : Lp (X Ω) 2 μ) :=
  √(K * ‖(val Ω).compLpL 2 μ u‖ * ‖(curl Ω).compLpL 2 μ u‖)

variable (l : VelocityInterpolation Ω K)
include l

private theorem q_nonneg (v : X Ω) : 0 ≤ Q K v :=
  mul_nonneg (mul_nonneg l.nonneg (norm_nonneg _)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem root_bound (u : Lp (X Ω) 2 μ) :
    MemLp (fun t => √(Q K (u t))) 2 μ ∧
    √(∫ t, √(Q K (u t)) ^ 2 ∂μ) ≤ scale K u := by
  let v := (val Ω).compLpL 2 μ u
  let z := (curl Ω).compLpL 2 μ u
  have he : (fun t => √(Q K (u t)) ^ 2) =ᵐ[μ] fun t => K * (‖v t‖ * ‖z t‖) := by
    filter_upwards [(val Ω).coeFn_compLpL u,(curl Ω).coeFn_compLpL u] with t hv hz
    rw [Real.sq_sqrt (l.q_nonneg _)]
    simp only [v,z,hv,hz,Q,mul_assoc]
  have hv := (Lp.memLp v).norm
  have hz := (Lp.memLp z).norm
  constructor
  · have hc : Continuous (fun x : X Ω => √(Q K x)) := by unfold Q; fun_prop
    apply (memLp_two_iff_integrable_sq (hc.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))).mpr
    exact ((hv.integrable_mul hz).const_mul K).congr he.symm
  unfold scale
  apply Real.sqrt_le_sqrt
  rw [integral_congr_ae he,integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ l.nonneg
  have h := cauchy hv hz (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [← Lp.norm_sq_eq_integral_norm_sq,← Lp.norm_sq_eq_integral_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  exact h

private theorem cross_bound (u w : Lp (X Ω) 2 μ) :
    Integrable (fun t => √(Q K (u t)) * √(Q K (w t))) μ ∧
    (∫ t, √(Q K (u t)) * √(Q K (w t)) ∂μ) ≤ scale K u * scale K w := by
  obtain ⟨hu,hu'⟩ := l.root_bound u
  obtain ⟨hw,hw'⟩ := l.root_bound w
  exact ⟨hu.integrable_mul hw,
    (cauchy hu hw (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans
      (mul_le_mul hu' hw' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

private theorem row_delta (i : Fin 2) (u w : X Ω) :
    ‖l.row i u u - l.row i w w‖ ≤
      √(Q K (u-w)) * √(Q K u) + √(Q K w) * √(Q K (u-w)) := by
  have h₁ := l.row_add_left i (u-w) w u
  have h₂ := l.row_add_right i w (u-w) w
  rw [sub_add_cancel] at h₁ h₂
  have h : l.row i u u - l.row i w w = l.row i (u-w) u + l.row i w (u-w) := by
    rw [h₁,h₂]
    abel
  rw [h,← Real.sqrt_mul (l.q_nonneg _),← Real.sqrt_mul (l.q_nonneg _)]
  exact (norm_add_le _ _).trans (add_le_add (l.row_norm _ _ _) (l.row_norm _ _ _))

/-- A quantitative L¹ estimate on the stress difference. -/
private theorem stress_delta (i : Fin 2) (u w : Lp (X Ω) 2 μ)
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) (hw : ∀ᵐ t ∂μ, ‖val Ω (w t)‖ ≤ E) :
    (∫ t, ‖l.stress i u he t - l.stress i w hw t‖ ∂μ) ≤
      scale K (u-w) * scale K u + scale K w * scale K (u-w) := by
  obtain ⟨ha,ha'⟩ := l.cross_bound (u-w) u
  obtain ⟨hb,hb'⟩ := l.cross_bound w (u-w)
  refine le_trans ?_ (add_le_add ha' hb')
  rw [← integral_add ha hb]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (ha.add hb)
  filter_upwards [Lp.coeFn_sub u w,(l.stress_mem i u he).coeFn_toLp,
    (l.stress_mem i w hw).coeFn_toLp] with t h hu hw'
  simp only [stress,hu,hw',h,Pi.sub_apply,Pi.add_apply]
  exact l.row_delta _ _ _

/-- Each stress is integrable in time, also for an infinite time measure. -/
theorem stress_integrable (i : Fin 2) (u : Lp (X Ω) 2 μ)
    (he : ∀ᵐ t ∂μ, ‖val Ω (u t)‖ ≤ E) : Integrable (l.stress i u he) μ := by
  refine (l.cross_bound u u).1.mono' (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(l.stress_mem i u he).coeFn_toLp] with t ht
  rw [stress,ht,← Real.sqrt_mul (l.q_nonneg _)]
  exact l.row_norm _ _ _

set_option maxHeartbeats 1000000 in
/-- Strong velocity convergence in L² and a uniform curl bound imply
strong stress convergence in L¹ in time, with values in spatial L². -/
theorem stress_limit (i : Fin 2) (u : ℕ → Lp (X Ω) 2 μ) (w : Lp (X Ω) 2 μ)
    (he : ∀ n, ∀ᵐ t ∂μ, ‖val Ω (u n t)‖ ≤ E)
    (hw : ∀ᵐ t ∂μ, ‖val Ω (w t)‖ ≤ E)
    (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop (𝓝 ((val Ω).compLpL 2 μ w))) :
    Tendsto (fun n => ∫ t, ‖l.stress i (u n) (he n) t - l.stress i w hw t‖ ∂μ)
      atTop (𝓝 0) := by
  let V := (val Ω).compLpL 2 μ
  let C := (curl Ω).compLpL 2 μ
  let a (n : ℕ) := √(K * ‖V (u n) - V w‖ * (M + ‖C w‖))
  let b (n : ℕ) := √(K * ‖V (u n)‖ * M)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (((hv.sub_const (V w)).norm.const_mul K).mul_const (M + ‖C w‖)).sqrt
    simpa only [V,sub_self,norm_zero,mul_zero,zero_mul,Real.sqrt_zero] using h
  have hb' : Tendsto b atTop (𝓝 (√(K * ‖V w‖ * M))) :=
    ((hv.norm.const_mul K).mul_const M).sqrt
  apply squeeze_zero (g := fun n => a n * b n + scale K w * a n)
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  · intro n
    have hd : scale K (u n-w) ≤ a n := by
      change √(K * ‖V (u n - w)‖ * ‖C (u n - w)‖) ≤ _
      rw [V.map_sub,C.map_sub]
      have hc : ‖C (u n) - C w‖ ≤ M + ‖C w‖ :=
        (norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc
        (mul_nonneg l.nonneg (norm_nonneg _)))
    have hu : scale K (u n) ≤ b n :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hb n) (mul_nonneg l.nonneg (norm_nonneg _)))
    exact (l.stress_delta i (u n) w (he n) hw).trans
      (add_le_add (mul_le_mul hd hu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)))
  simpa only [zero_mul,mul_zero,add_zero] using
    (ha.mul hb').add (ha.const_mul (scale K w))

end LocalizedBoundary.VelocityInterpolation
