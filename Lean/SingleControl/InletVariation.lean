module
public import SingleControl.InletRatio
import Mathlib.Tactic.FieldSimp

/-! # Smooth positive variations of a normalized inlet -/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter MeasureTheory Planar.ArcControl LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c) {g : ℝ → ℝ}

def changed (g : ℝ → ℝ) (a y : ℝ) : ℝ := (1 + a * g y) * p.u y

def mass (g : ℝ → ℝ) (a : ℝ) : ℝ := 1 + a * ∫ x, g x * p.u x

theorem changed_smooth (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (changed p g a) :=
  (contDiff_const.add (contDiff_const.mul hg)).mul p.smooth_u

theorem changed_mass (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    (∫ x, changed p g a x) = mass p g a := by
  have hc : HasCompactSupport p.u :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
      fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.in_off y h))
  have hi : Integrable p.u := p.smooth_u.continuous.integrable_of_hasCompactSupport hc
  have hj : Integrable (fun x => g x * p.u x) :=
    (hg.continuous.mul p.smooth_u.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [changed,add_mul,one_mul,mul_assoc,mass]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,p.mass_u]

/-- The outlet is unchanged and all normalizations are positive close
to parameter zero. The perturbing factor need only be smooth. -/
theorem variations (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), 0 < mass p g a ∧ ∃ r : Densities c,
      r.v = p.v ∧ r.u = fun y => changed p g a y / mass p g a := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c.L)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hc : Continuous (mass p g) := continuous_const.add (continuous_id.mul continuous_const)
  have hs : Continuous (fun a : ℝ => |a| * M) := continuous_id.abs.mul continuous_const
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < mass p g 0 by simp [mass])),
    hs.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| * M < 1 by simp))] with a ha h
  have hm : 0 < mass p g a := ha
  have hx (y : ℝ) (hy : y ∈ Ioo 0 c.L) : 0 < changed p g a y := by
    have hb : |a * g y| < 1 := by
      rw [abs_mul,← Real.norm_eq_abs (g y)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM y (Ioo_subset_Icc_self hy))
        (abs_nonneg a)) h
    exact mul_pos (by linarith [(abs_lt.mp hb).1]) (p.in_pos y hy)
  refine ⟨hm,⟨⟨fun y => changed p g a y / mass p g a,p.v,(changed_smooth p hg a).div_const _,
    p.smooth_v,fun y hy => div_pos (hx y hy) hm,fun y hy => ?_,p.out_pos,p.out_off,
    ?_,p.mass_v⟩,rfl,rfl⟩⟩
  · simp [changed,p.in_off y hy]
  · rw [integral_div,changed_mass p hg,div_self hm.ne']

theorem variation_deriv {r : Densities c} {a : ℝ} (hg : ContDiff ℝ ∞ g)
    (hr : r.u = fun y => changed p g a y / mass p g a) (x : ℝ) :
    deriv r.u x = ((a * deriv g x) * p.u x + (1 + a * g x) * deriv p.u x) / mass p g a := by
  rw [hr]
  exact (((((hg.differentiable (by simp) x).hasDerivAt.const_mul a).const_add 1).mul
    (p.smooth_u.differentiable (by simp) x).hasDerivAt).div_const _).deriv

theorem overlap_variations (hφ : Trace c φ) (hn : φ ≠ 0) (ho : ¬ Overlap p φ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < mass p id a ∧ ∃ r : Densities c,
      r.v = p.v ∧ (r.u = fun y => changed p id a y / mass p id a) ∧ Overlap r φ := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hx' : φ x ≠ 0 := hx
  have hi : x ∈ Ioo 0 c.L := by_contra fun h => hx' (hφ.off x h)
  have hd : deriv p.u x = 0 := by_contra fun h => ho ⟨x,hi,mul_ne_zero hx' h⟩
  filter_upwards [(variations p contDiff_id).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a h ha
  obtain ⟨hm,r,hv,hr⟩ := h
  refine ⟨hm,r,hv,hr,x,hi,mul_ne_zero hx' ?_⟩
  rw [variation_deriv p contDiff_id hr,hd,deriv_id,mul_one,mul_zero,add_zero]
  exact (div_pos (mul_pos (show 0 < a from ha) (p.in_pos x hi)) hm).ne'

end SingleControl.Inlet
