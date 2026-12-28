module
public import SingleControl.Theorems.LensTranslation

/-! # Averaging against the exact normalized overlap -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

theorem density_continuous (s : ℝ) (n : Plane) (t : ℝ) : Continuous (density s n t) :=
  (weight_continuous s n t).div_const _

theorem density_compact (hn : Planar.Overlap.sq n = 1) (s t : ℝ) :
    HasCompactSupport (density s n t) := by
  refine FlowAnalysis.Periodization.hasCompactSupport_of_support_bound
    (B := radius s t) fun p hp => weight_support hn s t p ?_
  exact fun h => hp (by simp [density,h])

theorem weighted_integrable (hn : Planar.Overlap.sq n = 1) (s t : ℝ)
    {f : Plane → ℝ} (hf : Continuous f) : Integrable (fun p => density s n t p * f p) :=
  ((density_continuous s n t).mul hf).integrable_of_hasCompactSupport
    (density_compact hn s t).mul_right

theorem jensen (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    {f : Plane → ℝ} (hf : Continuous f) :
    (∫ p, density s n t p * f p)^2 ≤ ∫ p, density s n t p * f p^2 := by
  let a := ∫ p, density s n t p * f p
  have h₁ := (density_integrable hn s t).mul_const (a^2)
  have h₂ : Integrable (fun p => density s n t p * f p^2) :=
    weighted_integrable hn s t (hf.pow 2)
  have h₃ := (weighted_integrable hn s t hf).const_mul (2*a)
  have h : (∫ p, 2*a * (density s n t p * f p)) ≤
      ∫ p, density s n t p * a^2 + density s n t p * f p^2 := by
    refine integral_mono h₃ (h₁.add h₂) fun p => ?_
    change _ ≤ density s n t p * a^2 + density s n t p * f p^2
    nlinarith only [mul_nonneg (density_nonneg hn ht hts p) (sq_nonneg (a-f p))]
  rw [integral_const_mul,integral_add h₁ h₂,integral_mul_const,density_mass hn ht hts] at h
  unfold a at h
  linarith only [h]

/-- The error at a fixed displacement, before taking the weighted mean. -/
def term (n : Plane) (t : ℝ) (φ : Plane → ℝ) (x : Plane) (j : Entry) (p : Plane) : ℝ :=
  (φ (x-p)-φ x) * projection n j - φ (x-p) * (projection p j / t^2)

theorem term_continuous (hφ : Continuous φ) (n : Plane) (t : ℝ) (x : Plane) (j : Entry) :
    Continuous (term n t φ x j) := by
  have hp : Continuous (fun p : Plane => projection p j) := by
    cases j <;> simp only [projection] <;> fun_prop
  have hg := hφ.comp (continuous_const (y := x) |>.sub continuous_id)
  exact ((hg.sub continuous_const).mul continuous_const).sub (hg.mul (hp.div_const _))

theorem average_sub (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (j : Entry) (x : Plane) :
    average s n t φ j x - target n φ j x =
      ∫ p, density s n t p * term n t φ x j p := by
  obtain ⟨_,hC⟩ := hc.exists_bound_of_continuous hφ
  have hi := integrable_testConvolution hφ hC (kernel_integrable hn s t j) x
  have he : (∫ p, density s n t p * target n φ j x) = target n φ j x := by
    rw [integral_mul_const,density_mass hn ht hts,one_mul]
  rw [← he]
  unfold Planar.Overlap.average testConvolution
  rw [← integral_sub hi ((density_integrable hn s t).mul_const _)]
  apply integral_congr_ae
  filter_upwards with p
  rw [kernel_formula hn ht hts,smul_eq_mul,target,term]
  ring

theorem average_square (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (j : Entry) (x : Plane) :
    (average s n t φ j x - target n φ j x)^2 ≤
      ∫ p, density s n t p * (term n t φ x j p)^2 := by
  rw [average_sub hn ht hts hφ hc]
  exact jensen hn ht hts (term_continuous hφ n t x j)

end SingleControl.Theorems.Lens
