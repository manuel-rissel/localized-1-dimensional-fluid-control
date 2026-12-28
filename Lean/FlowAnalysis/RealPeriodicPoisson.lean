module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothHelmholtz
public import FlowAnalysis.PlanarHarmonic

@[expose] public section

/-!
# A real smooth periodic Poisson solver with its actual normalization

For every smooth unit-periodic real planar function f, the constructed
real function p has zero normalized Haar mean and satisfies
Delta p = mean(f) - f. All derivatives in this equation are actual
Frechet derivatives. The normalized Haar mean is also identified with
the Lebesgue integral over any closed unit square.
-/

noncomputable section

namespace FlowAnalysis.RealPeriodicPoisson

open Set MeasureTheory TorusFourier TorusSmooth Periodization LocalTorusForcing
open PeriodicInverseLaplacian SmoothHelmholtz ViscousProfiles PlanarHarmonic

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

def realMean (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) : ℝ :=
  ∫ q : Torus, ((ofRealPeriodic f hf hp).val q).re

theorem realMean_eq_re_scalarMean (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) :
    realMean f hf hp = (scalarMean (ofRealPeriodic f hf hp)).re := by
  have hi : Integrable (ofRealPeriodic f hf hp).val :=
    (ofRealPeriodic f hf hp).val.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact Complex.reCLM.integral_comp_comm hi

theorem realMean_eq_cell (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) (a b : ℝ) :
    realMean f hf hp = ∫ p in Icc (a, b) (a + 1, b + 1), f p := by
  unfold realMean
  exact TorusIntegration.integral_eq_cell
    (fun q => ((ofRealPeriodic f hf hp).val q).re)
    (Complex.continuous_re.comp (ofRealPeriodic f hf hp).val.continuous) a b

/-- The actual real part of the synthesized zero-mode-normalized inverse. -/
def realInverseLaplacian (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) : Plane → ℝ :=
  fun p => (pullback (inverseLaplacian (ofRealPeriodic f hf hp)).val p).re

theorem realInverseLaplacian_contDiff (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) :
    ContDiff ℝ (⊤ : ℕ∞) (realInverseLaplacian f hf hp) :=
  Complex.reCLM.contDiff.comp (inverseLaplacian (ofRealPeriodic f hf hp)).property

theorem realInverseLaplacian_periodic (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) (p : Plane) (n : Lattice) :
    realInverseLaplacian f hf hp (p + shift 1 n) = realInverseLaplacian f hf hp p :=
  congrArg Complex.re (pullback_shift _ p n)

theorem realInverseLaplacian_mean_zero (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) :
    realMean (realInverseLaplacian f hf hp) (realInverseLaplacian_contDiff f hf hp)
      (realInverseLaplacian_periodic f hf hp) = 0 := by
  have he : (fun q : Torus => ((ofRealPeriodic (realInverseLaplacian f hf hp)
      (realInverseLaplacian_contDiff f hf hp) (realInverseLaplacian_periodic f hf hp)).val q).re) =
      fun q : Torus => ((inverseLaplacian (ofRealPeriodic f hf hp)).val q).re := by
    funext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    rfl
  unfold realMean
  rw [he]
  have hi : Integrable (inverseLaplacian (ofRealPeriodic f hf hp)).val :=
    (inverseLaplacian (ofRealPeriodic f hf hp)).val.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr := Complex.reCLM.integral_comp_comm hi
  change (∫ q : Torus, ((inverseLaplacian (ofRealPeriodic f hf hp)).val q).re) =
    (scalarMean (inverseLaplacian (ofRealPeriodic f hf hp))).re at hr
  rw [hr, inverseLaplacian_mean_zero, Complex.zero_re]

theorem realInverseLaplacian_cell_mean_zero (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) (a b : ℝ) :
    (∫ p in Icc (a, b) (a + 1, b + 1), realInverseLaplacian f hf hp p) = 0 := by
  rw [← realMean_eq_cell _ (realInverseLaplacian_contDiff f hf hp)
    (realInverseLaplacian_periodic f hf hp), realInverseLaplacian_mean_zero]

theorem realInverseLaplacian_equation (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) (p : Plane) :
    scalarNegativeLaplacian (realInverseLaplacian f hf hp) p = f p - realMean f hf hp := by
  unfold realInverseLaplacian
  rw [negativeLaplacianScalar_real_pullback, negativeLaplacian_inverse]
  change ((f p : ℂ) - scalarMean (ofRealPeriodic f hf hp)).re = f p - realMean f hf hp
  rw [Complex.sub_re, Complex.ofReal_re, realMean_eq_re_scalarMean]

/-- The classical coordinate Laplacian, with the normalization and sign
required by the compact-logarithm parametrix construction. -/
theorem coordinateLaplacian_realInverseLaplacian (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) (p : Plane) :
    coordinateLaplacian (realInverseLaplacian f hf hp) p = realMean f hf hp - f p := by
  rw [coordinateLaplacian_eq_directional _ _
    ((contDiff_infty.mp (realInverseLaplacian_contDiff f hf hp) 2).contDiffAt)]
  have he := realInverseLaplacian_equation f hf hp p
  change -(_ + _) = _ at he
  dsimp only [Concentration.directionalWord] at he
  linarith

theorem coordinateLaplacian_realInverseLaplacian_of_mean_zero (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p)
    (hmean : realMean f hf hp = 0) (p : Plane) :
    coordinateLaplacian (realInverseLaplacian f hf hp) p = -f p := by
  rw [coordinateLaplacian_realInverseLaplacian, hmean, zero_sub]

end FlowAnalysis.RealPeriodicPoisson
