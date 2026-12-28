module

public import Planar.Arcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The arclength moment in the single-inlet test

Use arclength on (0,L), so the signed distance from its midpoint is y − L/2.
The formulas are for the given densities and impose no condition on their maxima.
-/
@[expose] public noncomputable section

namespace SingleControl.Inlet
open Set MeasureTheory Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)

def moment (φ : ℝ → ℝ) : ℝ :=
  ∫ y in (0:ℝ)..c.L, (y - c.L/2) * deriv p.u y * φ y

def Overlap (φ : ℝ → ℝ) : Prop :=
  ∃ y ∈ Ioo (0 : ℝ) c.L, φ y * deriv p.u y ≠ 0

/-- The trace vanishes off the inlet. Its endpoint values are also zero. -/
structure Trace (c : Arcs Ω Γ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  off : ∀ y ∉ Ioo (0 : ℝ) c.L, φ y = 0

theorem inlet_trace : Trace c p.u := ⟨p.smooth_u,p.in_off⟩

theorem inlet_nonneg (y : ℝ) : 0 ≤ p.u y := by
  by_cases hy : y ∈ Ioo 0 c.L
  · exact (p.in_pos y hy).le
  · exact le_of_eq (p.in_off y hy).symm

theorem normal_balanced :
    (∫ y, p.v y - p.u y) = 0 := by
  have hu : Integrable p.u := p.smooth_u.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.in_off y h)))
  have hv : Integrable p.v := p.smooth_v.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Icc c.d c.e) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.out_off y h)))
  rw [integral_sub hv hu,p.mass_u,p.mass_v,sub_self]

theorem diagonal :
    moment p p.u = -(1/2:ℝ) * ∫ y in (0:ℝ)..c.L, p.u y ^ 2 := by
  have hd := p.smooth_u.differentiable (by simp)
  have hc := p.smooth_u.continuous
  have hd' := p.smooth_u.continuous_deriv (by simp)
  have hz : p.u 0 = 0 := p.in_off 0 (by simp)
  have he : p.u c.L = 0 := p.in_off c.L (by simp)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := c.L) (u := fun y => y - c.L/2) (u' := fun _ => (1 : ℝ))
    (v := fun y => p.u y ^ 2) (v' := fun y => 2 * p.u y * deriv p.u y)
    (continuous_id.sub continuous_const).continuousOn (hc.pow 2).continuousOn
    (fun y _ => (hasDerivAt_id' y).sub_const _)
    (fun y _ => by simpa [Pi.pow_def] using (hd y).hasDerivAt.pow 2)
    (continuous_const.intervalIntegrable _ _) (((continuous_const.mul hc).mul hd').intervalIntegrable _ _)
  have hdouble : 2 * moment p p.u = ∫ y in (0:ℝ)..c.L,
      (y - c.L/2) * (2 * p.u y * deriv p.u y) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring
  simp only [hz,he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    sub_zero,one_mul] at hi
  linarith

theorem diagonal_neg : moment p p.u < 0 := by
  have h : 0 < ∫ y in (0:ℝ)..c.L, p.u y ^ 2 := by
    have hm : c.L/2 ∈ Ioo 0 c.L := ⟨half_pos c.pos,half_lt_self c.pos⟩
    exact intervalIntegral.integral_pos c.pos (p.smooth_u.continuous.pow 2).continuousOn
      (fun y _ => sq_nonneg _) ⟨_,Ioo_subset_Icc_self hm,pow_pos (p.in_pos _ hm) _⟩
  rw [diagonal]
  exact mul_neg_of_neg_of_pos (by norm_num) h

theorem overlap_of_moment {φ : ℝ → ℝ} (hφ : Trace c φ)
    (hm : moment p φ ≠ 0) : Overlap p φ := by
  by_contra hn
  apply hm
  unfold moment
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  intro y _
  have h : φ y * deriv p.u y = 0 := by
    by_cases hy : y ∈ Ioo (0:ℝ) c.L
    · exact by_contra fun h => hn ⟨y,hy,h⟩
    · rw [hφ.off _ hy,zero_mul]
  dsimp only
  rw [mul_assoc,mul_comm (deriv p.u y),h,mul_zero]

theorem standard_overlap : Overlap p p.u :=
  overlap_of_moment p (inlet_trace p) (diagonal_neg p).ne

theorem moment_of_parity {φ : ℝ → ℝ}
    (he : ∀ y, p.u (c.L-y) = p.u y) (ho : ∀ y, φ (c.L-y) = -φ y) :
    moment p φ = 0 := by
  have hd := p.smooth_u.differentiable (by simp)
  have hd' (y : ℝ) : deriv p.u (c.L-y) = -deriv p.u y := by
    have h := ((hd (c.L-y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_sub c.L)).deriv
    have hfun : p.u ∘ (fun x => c.L - x) = p.u := funext he
    rw [hfun] at h
    linarith
  let w := fun y => (y - c.L/2) * deriv p.u y * φ y
  have h : (∫ y in (0:ℝ)..c.L, w (c.L-y)) = -(∫ y in (0:ℝ)..c.L, w y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [w,hd',ho]
    ring
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at h
  change (∫ y in (0:ℝ)..c.L, w y) = 0
  linarith

theorem perturb {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    moment p (fun y => φ y + t * p.u y) = moment p φ + t * moment p p.u := by
  have hc : Continuous (fun y => (y - c.L/2) * deriv p.u y) :=
    (continuous_id.sub continuous_const).mul (p.smooth_u.continuous_deriv (by simp))
  unfold moment
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (f := fun y => (y - c.L/2) * deriv p.u y * φ y)
    (g := fun y => t * ((y - c.L/2) * deriv p.u y * p.u y))
    ((hc.mul hφ).intervalIntegrable _ _)
    ((continuous_const.mul (hc.mul p.smooth_u.continuous)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  ring

theorem unique_failure {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (ha : moment p (fun y => φ y + a * p.u y) = 0)
    (hb : moment p (fun y => φ y + b * p.u y) = 0) : a = b := by
  rw [perturb p hφ] at ha hb
  exact mul_right_cancel₀ (diagonal_neg p).ne (by linarith)

theorem arbitrarily_small_perturbation {φ : ℝ → ℝ} (hφ : Trace c φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) δ, Trace c (fun y => φ y + t * p.u y) ∧
      moment p (fun y => φ y + t * p.u y) ≠ 0 := by
  have ht (t : ℝ) : Trace c (fun y => φ y + t * p.u y) :=
    ⟨hφ.smooth.add (contDiff_const.mul p.smooth_u),fun y hy => by
      rw [hφ.off y hy,p.in_off y hy,mul_zero,add_zero]⟩
  obtain ⟨a,ha,hb⟩ := exists_between hδ
  obtain ⟨b,hc,hd⟩ := exists_between hb
  by_cases hz : moment p (fun y => φ y + a * p.u y) = 0
  · exact ⟨b,⟨ha.trans hc,hd⟩,ht b,fun he => hc.ne (unique_failure p hφ.smooth.continuous hz he)⟩
  · exact ⟨a,⟨ha,hb⟩,ht a,hz⟩

end SingleControl.Inlet
