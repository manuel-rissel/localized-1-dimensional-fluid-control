module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProduct

@[expose] public section

/-!
# Interpolation in the actual Fourier Sobolev scale

Cauchy--Schwarz is applied to the actual unweighted and twice-weighted
Fourier coefficient sequences. It gives the midpoint inequality with
constant one, without postulating an interpolation operator. Consequently
L2 convergence together with a uniform H^{2m} bound gives H^m convergence.
All comparisons refer to the same underlying torus L2 field.
-/

noncomputable section

namespace FlowAnalysis.SobolevInterpolation

open Filter Set
open scoped Topology ENNReal
open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open SobolevProduct SobolevLens CoreTransportSobolev

theorem sobolevWeight_double (s : ℝ) (k : Frequency) :
    sobolevWeight (2 * s) k = (sobolevWeight s k) ^ 2 := by
  have hb : 0 < 1 + squaredFrequency k := by
    rw [squaredFrequency_coordinates]
    positivity
  unfold sobolevWeight
  rw [sq, ← Real.rpow_add hb]
  congr 1
  ring

/-- Midpoint interpolation for any two actual Sobolev representatives of
the same field, including negative orders when those representatives exist. -/
theorem norm_sq_le_L2_mul_high {s : ℝ} (u : Sobolev s) (v : Sobolev (2 * s))
    (heq : u.val = v.val) : ‖u‖ ^ 2 ≤ ‖u.val‖ * ‖v‖ := by
  have h := lp.tsum_mul_le_mul_norm'
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    (normSequence (fourier u.val)) (normSequence (weighted (2 * s) v))
  have hpoint : ∀ k : Frequency,
      ‖normSequence (fourier u.val) k‖ * ‖normSequence (weighted (2 * s) v) k‖ =
        ‖weighted s u k‖ ^ 2 := by
    intro k
    change ‖‖fourier u.val k‖‖ * ‖‖weighted (2 * s) v k‖‖ = _
    rw [norm_norm, norm_norm]
    simp only [weighted_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _)]
    rw [← heq, sobolevWeight_double]
    ring
  simp only [hpoint, norm_normSequence, fourier.norm_map] at h
  rw [← FourierTranspose.norm_sq_eq_tsum] at h
  exact h

theorem norm_le_sqrt_L2_mul_high {s : ℝ} (u : Sobolev s) (v : Sobolev (2 * s))
    (heq : u.val = v.val) : ‖u‖ ≤ Real.sqrt (‖u.val‖ * ‖v‖) := by
  apply (Real.le_sqrt (norm_nonneg u) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  exact norm_sq_le_L2_mul_high u v heq

theorem norm_sq_le_L2_mul_high_of_order_eq {s t : ℝ} (ht : t = 2 * s)
    (u : Sobolev s) (v : Sobolev t) (heq : u.val = v.val) :
    ‖u‖ ^ 2 ≤ ‖u.val‖ * ‖v‖ := by
  have hweight (k : Frequency) : sobolevWeight t k = (sobolevWeight s k) ^ 2 := by
    rw [ht, sobolevWeight_double]
  have h := lp.tsum_mul_le_mul_norm'
    (show (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal by
      simpa using Real.HolderConjugate.two_two)
    (normSequence (fourier u.val)) (normSequence (weighted t v))
  have hpoint : ∀ k : Frequency,
      ‖normSequence (fourier u.val) k‖ * ‖normSequence (weighted t v) k‖ =
        ‖weighted s u k‖ ^ 2 := by
    intro k
    change ‖‖fourier u.val k‖‖ * ‖‖weighted t v k‖‖ = _
    rw [norm_norm, norm_norm]
    simp only [weighted_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos _ _)]
    rw [← heq, hweight]
    ring
  simp only [hpoint, norm_normSequence, fourier.norm_map] at h
  rw [← FourierTranspose.norm_sq_eq_tsum] at h
  exact h

theorem norm_ofSmoothVector_sq_le_L2_mul_high (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector m u‖ ^ 2 ≤ ‖vectorL2 u‖ * ‖ofSmoothVector (2 * m) u‖ :=
  norm_sq_le_L2_mul_high_of_order_eq (by norm_num)
    (ofSmoothVector m u) (ofSmoothVector (2 * m) u) rfl

theorem norm_planarSobolev_sq_le_L2_mul_high (m : ℕ) (u : (ℝ × ℝ) → ℝ × ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ‖planarSobolev m u hu hp‖ ^ 2 ≤
      ‖(planarSobolev m u hu hp).val‖ * ‖planarSobolev (2 * m) u hu hp‖ :=
  norm_ofSmoothVector_sq_le_L2_mul_high m (ofPeriodicPlanar u hu hp)

/-- This equality is established at the actual L2 representative before
applying interpolation to a difference. -/
theorem ofSmoothVector_vectorSub (m : ℕ) (u v : SmoothVector) :
    ofSmoothVector m (vectorSub u v) = ofSmoothVector m u - ofSmoothVector m v :=
  Subtype.ext (vectorL2_sub u v)

theorem norm_smooth_sub_sq_le_L2_mul_high (m : ℕ) (u v : SmoothVector) :
    ‖ofSmoothVector m u - ofSmoothVector m v‖ ^ 2 ≤
      ‖vectorL2 u - vectorL2 v‖ * ‖ofSmoothVector (2 * m) u - ofSmoothVector (2 * m) v‖ := by
  have h := norm_ofSmoothVector_sq_le_L2_mul_high m (vectorSub u v)
  rw [ofSmoothVector_vectorSub, ofSmoothVector_vectorSub, vectorL2_sub] at h
  exact h

theorem norm_smooth_sub_le_of_bounds (m : ℕ) (u v : SmoothVector) {ε M : ℝ}
    (hlow : ‖vectorL2 u - vectorL2 v‖ ≤ ε)
    (hhigh : ‖ofSmoothVector (2 * m) u - ofSmoothVector (2 * m) v‖ ≤ M) :
    ‖ofSmoothVector m u - ofSmoothVector m v‖ ≤ Real.sqrt (ε * M) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hlow
  have hM : 0 ≤ M := (norm_nonneg _).trans hhigh
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hε hM)).mpr
  exact (norm_smooth_sub_sq_le_L2_mul_high m u v).trans
    (mul_le_mul hlow hhigh (norm_nonneg _) hε)

/-- Interpolation also applies to actual differences; the representatives
are compared before taking their different Sobolev norms. -/
theorem norm_sub_sq_le_L2_mul_high {s : ℝ}
    (u₁ u₂ : Sobolev s) (v₁ v₂ : Sobolev (2 * s))
    (h₁ : u₁.val = v₁.val) (h₂ : u₂.val = v₂.val) :
    ‖u₁ - u₂‖ ^ 2 ≤ ‖u₁.val - u₂.val‖ * ‖v₁ - v₂‖ := by
  apply norm_sq_le_L2_mul_high (u₁ - u₂) (v₁ - v₂)
  change u₁.val - u₂.val = v₁.val - v₂.val
  rw [h₁, h₂]

theorem norm_sq_le_of_L2_high_bounds {s ε M : ℝ}
    (u : Sobolev s) (v : Sobolev (2 * s)) (heq : u.val = v.val)
    (hlow : ‖u.val‖ ≤ ε) (hhigh : ‖v‖ ≤ M) :
    ‖u‖ ^ 2 ≤ ε * M := by
  exact (norm_sq_le_L2_mul_high u v heq).trans
    (mul_le_mul hlow hhigh (norm_nonneg v) ((norm_nonneg u.val).trans hlow))

theorem norm_le_of_L2_high_bounds {s ε M : ℝ}
    (u : Sobolev s) (v : Sobolev (2 * s)) (heq : u.val = v.val)
    (hlow : ‖u.val‖ ≤ ε) (hhigh : ‖v‖ ≤ M) :
    ‖u‖ ≤ Real.sqrt (ε * M) := by
  have hε : 0 ≤ ε := (norm_nonneg u.val).trans hlow
  have hM : 0 ≤ M := (norm_nonneg v).trans hhigh
  exact (Real.le_sqrt (norm_nonneg u) (mul_nonneg hε hM)).mpr
    (norm_sq_le_of_L2_high_bounds u v heq hlow hhigh)

/-- The higher norm is only bounded, not assumed to converge. -/
theorem tendsto_zero_of_L2_and_bounded_high {ι : Type*} {l : Filter ι} {s M : ℝ}
    {u : ι → Sobolev s} {v : ι → Sobolev (2 * s)}
    (heq : ∀ i, (u i).val = (v i).val)
    (hlow : Tendsto (fun i => (u i).val) l (𝓝 0))
    (hhigh : ∀ᶠ i in l, ‖v i‖ ≤ M) :
    Tendsto u l (𝓝 0) := by
  have hscalar : Tendsto (fun i => Real.sqrt (‖(u i).val‖ * M)) l (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hlow.norm.mul_const M)
    simpa only [Function.comp_def, norm_zero, zero_mul, Real.sqrt_zero] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg (u i))) _ hscalar
  filter_upwards [hhigh] with i hi
  exact norm_le_of_L2_high_bounds (u i) (v i) (heq i) le_rfl hi

/-- Convergence to a prescribed actual Sobolev field follows from L2
convergence and bounded high-order errors. -/
theorem tendsto_of_L2_and_bounded_high {ι : Type*} {l : Filter ι} {s M : ℝ}
    {u : ι → Sobolev s} {v : ι → Sobolev (2 * s)}
    {u₀ : Sobolev s} {v₀ : Sobolev (2 * s)}
    (heq : ∀ i, (u i).val = (v i).val) (heq₀ : u₀.val = v₀.val)
    (hlow : Tendsto (fun i => (u i).val) l (𝓝 u₀.val))
    (hhigh : ∀ᶠ i in l, ‖v i - v₀‖ ≤ M) : Tendsto u l (𝓝 u₀) := by
  have hzero : Tendsto (fun i => u i - u₀) l (𝓝 0) := by
    apply tendsto_zero_of_L2_and_bounded_high
      (u := fun i => u i - u₀) (v := fun i => v i - v₀)
      (fun i => by
        change (u i).val - u₀.val = (v i).val - v₀.val
        rw [heq i, heq₀])
    · change Tendsto (fun i => (u i).val - u₀.val) l (𝓝 0)
      simpa only [sub_self] using hlow.sub_const u₀.val
    · exact hhigh
  have h := hzero.add_const u₀
  simpa only [sub_add_cancel, zero_add] using h

/-- The same interpolation upgrade is uniform on any parameter or time set.
Only the high-order errors are uniformly bounded; they need not converge. -/
theorem tendstoUniformlyOn_of_L2_and_bounded_high
    {ι α : Type*} {l : Filter ι} {s M : ℝ} {A : Set α}
    {u : ι → α → Sobolev s} {v : ι → α → Sobolev (2 * s)}
    {u₀ : α → Sobolev s} {v₀ : α → Sobolev (2 * s)}
    (hM : 0 ≤ M)
    (heq : ∀ i x, (u i x).val = (v i x).val)
    (heq₀ : ∀ x, (u₀ x).val = (v₀ x).val)
    (hlow : TendstoUniformlyOn (fun i x => (u i x).val) (fun x => (u₀ x).val) l A)
    (hhigh : ∀ᶠ i in l, ∀ x ∈ A, ‖v i x - v₀ x‖ ≤ M) :
    TendstoUniformlyOn u u₀ l A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hη : 0 < ε ^ 2 / (M + 1) := by positivity
  have hlo := (Metric.tendstoUniformlyOn_iff.mp hlow) (ε ^ 2 / (M + 1)) hη
  filter_upwards [hlo, hhigh] with i hi him
  intro x hx
  have hlowx : ‖(u i x).val - (u₀ x).val‖ < ε ^ 2 / (M + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hi x hx
  have hsq : ‖u i x - u₀ x‖ ^ 2 < ε ^ 2 := by
    calc
      _ ≤ ‖(u i x).val - (u₀ x).val‖ * ‖v i x - v₀ x‖ :=
        norm_sub_sq_le_L2_mul_high (u i x) (u₀ x) (v i x) (v₀ x) (heq i x) (heq₀ x)
      _ ≤ ‖(u i x).val - (u₀ x).val‖ * (M + 1) :=
        mul_le_mul_of_nonneg_left ((him x hx).trans (by linarith)) (norm_nonneg _)
      _ < _ := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hlowx
  have hn : ‖u i x - u₀ x‖ < ε := (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  simpa only [dist_eq_norm, norm_sub_rev] using hn

end FlowAnalysis.SobolevInterpolation
