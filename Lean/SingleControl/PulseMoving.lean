module

public import SingleControl.PulseCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving half-lines and a nontrivial zero-area pulse -/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

/-- Differentiate a compactly supported bump. The primitive is exactly
one at the midpoint and returns to zero at the final time. -/
theorem nonzero_shape : ∃ b : ℝ → ℝ, Shape b ∧ b ≠ 0 ∧ primitive b (1/2) = 1 := by
  let χ : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.mp χ.contDiff).2
  have h₀ : χ 0 = 0 := χ.zero_of_le_dist (by
    change (1:ℝ)/4 ≤ dist (0:ℝ) (1/2)
    norm_num [Real.dist_eq])
  have h₁ : χ 1 = 0 := χ.zero_of_le_dist (by
    change (1:ℝ)/4 ≤ dist (1:ℝ) (1/2)
    norm_num [Real.dist_eq])
  have hi (t : ℝ) : primitive (deriv χ) t = χ t := by
    unfold primitive
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((contDiff_infty_iff_deriv.mp χ.contDiff).1 s).hasDerivAt)
      (hs.continuous.intervalIntegrable 0 t),h₀,sub_zero]
  have hm : primitive (deriv χ) (1/2) = 1 := (hi _).trans χ.eventuallyEq_one.self_of_nhds
  refine ⟨deriv χ,⟨hs,tsupport_deriv_subset.trans ?_,(hi 1).trans h₁⟩,?_,hm⟩
  · rw [χ.tsupport_eq]
    intro t ht
    change dist t (1/2) ≤ (1:ℝ)/4 at ht
    rw [Real.dist_eq,abs_le] at ht
    constructor <;> linarith
  · intro h
    rw [h] at hm
    simp [primitive] at hm

namespace Cell
variable {b : ℝ → ℝ} {r : ℝ} (c : Cell b r)

/-- Mean-value formula along a spatial segment. -/
theorem increment {t x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ z : ℝ, |z-x| ≤ |y-x| ∧ c.H t y - c.H t x = c.Hz t z * (y-x) := by
  let f (θ : ℝ) := x + θ*(y-x)
  have hc : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have hd (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun u => c.H t (f u)) (c.Hz t (f θ) * (y-x)) θ := by
    have hp : 0 < f θ := by
      unfold f
      nlinarith [mul_pos hθ.1 hy,mul_pos (sub_pos.mpr hθ.2) hx]
    have hf : HasDerivAt f (y-x) θ := by
      simpa [f] using! (((hasDerivAt_id' θ).mul_const (y-x)).const_add x)
    exact (c.space t ht (f θ) hp).comp θ hf
  obtain ⟨θ,hθ,he⟩ := exists_hasDerivAt_eq_slope
    (fun u => c.H t (f u)) (fun u => c.Hz t (f u) * (y-x)) zero_lt_one
    ((c.H_cont t).comp hc).continuousOn hd
  refine ⟨f θ,?_,?_⟩
  · unfold f
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2.le
  · simpa [f] using he.symm

/-- Chain rule using only the two classical partial derivatives. -/
theorem path {g : ℝ → ℝ} {t w : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hg : HasDerivAt g w t) (hx : 0 < g t) :
    HasDerivAt (fun s => c.H s (g s)) (c.Ht t (g t) + c.Hz t (g t) * w) t := by
  have he : ∀ s : ℝ, ∃ z : ℝ, |z-g t| ≤ |g s-g t| ∧
      (s ∈ Icc (0:ℝ) 1 → 0 < g s → c.H s (g s)-c.H s (g t) = c.Hz s z * (g s-g t)) := by
    intro s
    by_cases h : s ∈ Icc (0:ℝ) 1 ∧ 0 < g s
    · obtain ⟨z,hz,he⟩ := c.increment h.1 hx h.2
      exact ⟨z,hz,fun _ _ => he⟩
    · exact ⟨g t,by rw [sub_self,abs_zero]; exact abs_nonneg _, fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose z hz heq using he
  have hz' : Tendsto z (𝓝 t) (𝓝 (g t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hg.continuousAt.tendsto ε hε] with s hs
    rw [Real.dist_eq] at hs ⊢
    exact (hz s).trans_lt hs
  have hlim : Tendsto (fun s => c.Hz s (z s)) (𝓝[≠] t) (𝓝 (c.Hz t (g t))) :=
    (c.contZ.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds hz')).mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((c.time t ht _ hx).tendsto_slope.add (hlim.mul hg.tendsto_slope)).congr' ?_
  have hmem : ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 := Icc_mem_nhds ht.1 ht.2
  have hpos : ∀ᶠ s in 𝓝 t, 0 < g s := hg.continuousAt.tendsto.eventually (lt_mem_nhds hx)
  filter_upwards [(hmem.and hpos).filter_mono nhdsWithin_le_nhds] with s hs
  simp only [slope_def_field]
  rw [← mul_div_assoc,← heq s hs.1 hs.2]
  ring

/-- With B = -∫ b the wall is at -r B. -/
def wallPosition (b : ℝ → ℝ) (r t : ℝ) : ℝ := r * primitive b t

def moving (t x : ℝ) : ℝ := c.H t (x - wallPosition b r t)

def movingZ (t x : ℝ) : ℝ := c.Hz t (x - wallPosition b r t)

theorem wall_return (hb : Shape b) (r : ℝ) :
    wallPosition b r 0 = 0 ∧ wallPosition b r 1 = 0 := by
  rw [wallPosition,wallPosition,hb.zero,mul_zero,primitive,intervalIntegral.integral_same,mul_zero]
  exact ⟨rfl,rfl⟩

theorem moving_data (hb : Shape b) :
    (∀ x : ℝ, 0 ≤ x → c.moving 0 x = 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, c.moving t (wallPosition b r t) = b t) ∧
    c.moving 1 = c.H 1 := by
  refine ⟨fun x hx => ?_,fun t ht => ?_,?_⟩
  · rw [moving,(wall_return hb r).1,sub_zero,c.init x hx]
  · rw [moving,sub_self,c.wall t ht]
  · funext x
    rw [moving,(wall_return hb r).2,sub_zero]

/-- Drift cancellation in the moving coordinate, on the open half-line. -/
theorem moving_heat (hb : Shape b) {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : wallPosition b r t < x) :
    HasDerivAt (c.moving t) (c.movingZ t x) x ∧
    ∃ v : ℝ, HasDerivAt (fun s => c.moving s x) v t ∧ HasDerivAt (c.movingZ t) v x := by
  have hf := hb.smooth.continuous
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

end Cell
end SingleControl.Pulse
