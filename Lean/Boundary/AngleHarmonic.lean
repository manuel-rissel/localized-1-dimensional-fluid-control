module
public import Boundary.WallStream
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Harmonicity of the explicit stream

Rotation by −i takes the open upper half-plane to the right half-plane.
There the principal logarithm has imaginary part equal to the signed
arctangent in the stream formula. On every strip of positive height the
derivative is bounded by an integrable multiple of the flux.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter Real InnerProductSpace
open scoped Topology

variable {q s : ℝ → ℝ} {z : ℂ}

def rotated (u : ℝ) (z : ℂ) : ℂ := -Complex.I * (z-u)

private lemma rotated_re (u : ℝ) (z : ℂ) : (rotated u z).re = z.im := by
  simp [rotated]

private lemma rotated_slit (u : ℝ) (hz : 0 < z.im) : rotated u z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rwa [rotated_re]))

private lemma rotated_arg (u : ℝ) (hz : 0 < z.im) :
    (Complex.log (rotated u z)).im = -arctan ((z.re-u)/z.im) := by
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (rotated u z).re by rwa [rotated_re])))
  rw [Complex.log_im,← arctan_tan hh.1 hh.2,Complex.tan_arg]
  simp [rotated]
  rw [← neg_sub z.re u,neg_div,arctan_neg]

def angleSource (q s : ℝ → ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (q y : ℂ) * Complex.log (rotated (s y) z)

private def sourceD (q s : ℝ → ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (q y : ℂ) * (-Complex.I / rotated (s y) z)

private lemma source_deriv (q s : ℝ → ℝ) (hz : 0 < z.im) (y : ℝ) :
    HasDerivAt (fun w => angleSource q s w y) (sourceD q s z y) z := by
  have h : HasDerivAt (rotated (s y)) (-Complex.I) z := by
    unfold rotated
    simpa only [mul_one] using
      (((hasDerivAt_id' z).sub_const (s y : ℂ)).const_mul (-Complex.I))
  exact (h.clog (rotated_slit _ hz)).const_mul _

private lemma source_bound (q s : ℝ → ℝ) (y : ℝ) {δ : ℝ} (hd : 0 < δ) (hz : δ ≤ z.im) :
    ‖sourceD q s z y‖ ≤ |q y| / δ := by
  have he : δ ≤ ‖rotated (s y) z‖ :=
    hz.trans (by rw [← rotated_re (s y) z]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _))
  simp only [sourceD,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_neg,
    Complex.norm_I,mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd he

private lemma source_int (hq : Continuous q) (hk : HasCompactSupport q)
    (hs : Continuous s) (hz : 0 < z.im) : Integrable (angleSource q s z) := by
  have hc : Continuous (angleSource q s z) := by
    apply (Complex.continuous_ofReal.comp hq).mul
    exact (show Continuous (fun y => rotated (s y) z) by unfold rotated; fun_prop).clog
      (fun _ => rotated_slit _ hz)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro y hy
  exact subset_tsupport _ (fun h => hy (by simp [angleSource,h]))

/-- A holomorphic function whose imaginary part gives the stream. -/
def complexStream (q s : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((π⁻¹ : ℝ) : ℂ) * ∫ y, angleSource q s z y

theorem complexStream_holo (hq : Continuous q) (hk : HasCompactSupport q)
    (hs : Continuous s) : DifferentiableOn ℂ (complexStream q s) {z : ℂ | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  have ho : {w : ℂ | z.im/2 < w.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_lt_self hz)
  have hd := half_pos hz
  have hm : Measurable (sourceD q s z) := by unfold sourceD rotated; fun_prop
  have hi : Integrable q := hq.integrable_of_hasCompactSupport hk
  have hm' : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (angleSource q s w) volume := by
    filter_upwards [ho] with w hw using (source_int hq hk hs (hd.trans hw)).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := angleSource q s) (F' := sourceD q s) ho hm' (source_int hq hk hs hz) hm.aestronglyMeasurable
    (Eventually.of_forall fun y w hw => source_bound q s y hd (show z.im/2 < w.im from hw).le)
    (hi.abs.div_const (z.im/2))
    (Eventually.of_forall fun y w hw => source_deriv q s (hd.trans hw) y)).2
  unfold complexStream
  exact (h.const_mul ((π⁻¹ : ℝ) : ℂ)).differentiableAt.differentiableWithinAt

theorem complexStream_im (hq : Continuous q) (hk : HasCompactSupport q)
    (hs : Continuous s) (hz : 0 < z.im) :
    (complexStream q s z).im = wallStream q s (plane z) := by
  have hi : (∫ y, (angleSource q s z y).im) = (∫ y, angleSource q s z y).im :=
    Complex.imCLM.integral_comp_comm (source_int hq hk hs hz)
  rw [complexStream,Complex.im_ofReal_mul,← hi]
  simp only [angleSource,Complex.im_ofReal_mul,rotated_arg _ hz,mul_neg,integral_neg,
    wallStream,plane,Complex.equivRealProdCLM_apply]
  rw [div_eq_mul_inv,mul_comm,neg_mul]

/-- Harmonicity on the full open half-plane, independent of any wall regularity. -/
theorem wallStream_harmonic (hq : Continuous q) (hk : HasCompactSupport q)
    (hs : Continuous s) :
    HarmonicOnNhd (wallStream q s ∘ plane) {z : ℂ | 0 < z.im} := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  apply (harmonicAt_congr_nhds _).mp
    (((complexStream_holo hq hk hs).analyticOnNhd ho z hz).harmonicAt_im)
  filter_upwards [ho.eventually_mem hz] with w hw using complexStream_im hq hk hs hw

end LocalizedBoundary.HalfPlane
