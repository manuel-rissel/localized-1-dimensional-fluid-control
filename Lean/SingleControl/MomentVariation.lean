module
public import SingleControl.InletVariation
public import SingleControl.MirrorWall

/-! # The inlet moment when the vorticity trace is fixed

Writing g for the derivative of the centered arclength times the trace,
use f(1 + ag) before normalization. The slope of the unnormalized
moment along this path is minus the integral of f g². -/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter MeasureTheory Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c) {φ : ℝ → ℝ}

def centered (c : Arcs Ω Γ) (φ : ℝ → ℝ) (x : ℝ) := (x - c.L/2) * φ x

theorem Trace.centered_smooth (hφ : Trace c φ) : ContDiff ℝ ∞ (centered c φ) :=
  (contDiff_id.sub contDiff_const).mul hφ.smooth

theorem moment_parts (hφ : Trace c φ) :
    moment p φ = -(∫ x in (0:ℝ)..c.L, deriv (centered c φ) x * p.u x) := by
  obtain ⟨hg,hg'⟩ := contDiff_infty_iff_deriv.mp hφ.centered_smooth
  obtain ⟨hu,hu'⟩ := contDiff_infty_iff_deriv.mp p.smooth_u
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := c.L) hφ.centered_smooth.continuous.continuousOn p.smooth_u.continuous.continuousOn
    (fun x _ => (hg x).hasDerivAt) (fun x _ => (hu x).hasDerivAt)
    (hg'.continuous.intervalIntegrable _ _) (hu'.continuous.intervalIntegrable _ _)
  rw [p.in_off c.L (by simp),p.in_off 0 (by simp),mul_zero,mul_zero,sub_zero,zero_sub] at he
  refine Eq.trans (intervalIntegral.integral_congr ?_) he
  intro x _
  dsimp only [centered]
  ring

theorem Trace.centered_nonconstant (hφ : Trace c φ) (hn : φ ≠ 0) :
    ∃ x ∈ Ioo 0 c.L, deriv (centered c φ) x ≠ 0 := by
  by_contra! he
  obtain ⟨v,hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (hφ.centered_smooth.differentiable (by simp)).differentiableOn he
  have hv' := hv _ (show c.L/2 ∈ Ioo 0 c.L from ⟨half_pos c.pos,half_lt_self c.pos⟩)
  simp only [centered,sub_self,zero_mul] at hv'
  obtain ⟨a,b,hab,hs⟩ := hφ.interval hn
  have heq (y : ℝ) (hy : y ∈ Ioo a b) : y = c.L/2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((hv y (hs hy).1).trans hv'.symm)).resolve_right (hs hy).2)
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  obtain ⟨y,hxy,hyb⟩ := exists_between hxb
  exact hxy.ne ((heq x ⟨hax,hxb⟩).trans (heq y ⟨hax.trans hxy,hyb⟩).symm)

theorem moment_slope_pos (hφ : Trace c φ) (hn : φ ≠ 0) :
    0 < ∫ x in (0:ℝ)..c.L, (deriv (centered c φ) x)^2 * p.u x := by
  obtain ⟨y,hy,hd⟩ := hφ.centered_nonconstant hn
  have hc := (contDiff_infty_iff_deriv.mp hφ.centered_smooth).2.continuous
  exact intervalIntegral.integral_pos c.pos ((hc.pow 2).mul p.smooth_u.continuous).continuousOn
    (fun x _ => mul_nonneg (sq_nonneg _) (inlet_nonneg p _))
    ⟨y,Ioo_subset_Icc_self hy,mul_pos (sq_pos_of_ne_zero hd) (p.in_pos y hy)⟩

theorem moment_change (hφ : Trace c φ) {g : ℝ → ℝ} (hg : g = deriv (centered c φ))
    {a : ℝ} {r : Densities c} (hr : r.u = fun x => changed p g a x / mass p g a) :
    moment r φ = (moment p φ - a * ∫ x in (0:ℝ)..c.L, (g x)^2 * p.u x) / mass p g a := by
  have hc : Continuous g := hg.symm ▸ (contDiff_infty_iff_deriv.mp hφ.centered_smooth).2.continuous
  rw [moment_parts p hφ,moment_parts r hφ,← hg,hr,← neg_add']
  have hi : IntervalIntegrable (fun x => (g x)^2 * p.u x) volume 0 c.L := ((hc.pow 2).mul p.smooth_u.continuous).intervalIntegrable (0:ℝ) c.L
  have hj : IntervalIntegrable (fun x => g x * p.u x) volume 0 c.L :=
    (hc.mul p.smooth_u.continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    hj (hi.const_mul a),neg_div,
    ← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [changed]
  ring

theorem vary_density (hφ : Trace c φ) (hn : φ ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < mass p g a ∧ ∃ r : Densities c,
        r.v = p.v ∧ (r.u = fun y => changed p g a y / mass p g a) ∧
        moment r φ ≠ 0 ∧ Overlap r φ ∧ Reflection.NoReflection r φ := by
  let g := deriv (centered c φ)
  have hg : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp hφ.centered_smooth).2
  let w := ∫ x in (0:ℝ)..c.L, (g x)^2 * p.u x
  have hw : 0 < w := moment_slope_pos p hφ hn
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), moment p φ - a * w ≠ 0 := by
    by_cases he : moment p φ = 0
    · filter_upwards [self_mem_nhdsWithin] with a ha
      rw [he,zero_sub]
      exact neg_ne_zero.mpr (mul_pos (show 0 < a from ha) hw).ne'
    have hc : Continuous (fun a : ℝ => moment p φ - a * w) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    exact (hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using he)).filter_mono
      nhdsWithin_le_nhds
  refine ⟨g,hg,?_⟩
  filter_upwards [hp,(variations p hg).filter_mono nhdsWithin_le_nhds] with a ha h
  obtain ⟨hm,r,hv,hr⟩ := h
  have hne : moment r φ ≠ 0 := by
    rw [moment_change p hφ rfl hr]
    exact div_ne_zero ha hm.ne'
  exact ⟨hm,r,hv,hr,hne,Reflection.noReflection_of_moment hφ hne⟩

end SingleControl.Inlet
