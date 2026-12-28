module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothParametricIntegral
public import FlowAnalysis.RealPeriodicPoisson

@[expose] public section

/-!
# Smooth parameter dependence of actual torus means

The fixed unit-cell integral is expressed as two genuine compact interval
integrals.  This proves smooth dependence on arbitrary finite-dimensional
parameters.  Subtracting this actual Haar mean normalizes periodic scalar
families without assuming any regularity of a Poisson solver.
-/

noncomputable section

namespace FlowAnalysis.ParametricHaarMean

open Set MeasureTheory TorusFourier TorusSmooth LocalTorusForcing Periodization
open RealPeriodicPoisson SmoothParametricIntegral TorusIntegration

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

theorem torusMean_contDiff {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (y : E → Torus → V) (hy : ∀ a, Continuous (y a))
    (hlift : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × Plane => y p.1 (toTorus p.2))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => ∫ q : Torus, y a q) := by
  let F : (E × ℝ) × ℝ → V := fun p => y p.1.1 (toTorus (p.1.2, p.2))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hlift.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hinner := contDiff_infty_intervalIntegral F hF 0 1
  have houter := contDiff_infty_intervalIntegral
    (fun p : E × ℝ => ∫ z in (0 : ℝ)..1, F (p, z)) hinner 0 1
  have heq : (fun a => ∫ q : Torus, y a q) =
      fun a => ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, F ((a, x), z) := by
    funext a
    simpa only [F, zero_add] using integral_eq_iterated (y a) (hy a) 0 0
  rw [heq]
  exact houter

theorem realMean_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → Plane → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ a p n, F a (p + shift 1 n) = F a p) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => realMean (F a)
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp a)) := by
  apply torusMean_contDiff
    (fun a q => ((ofRealPeriodic (F a)
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp a)).val q).re)
  · intro a
    exact Complex.continuous_re.comp (ofRealPeriodic _ _ _).val.continuous
  · exact hF

theorem realMean_sub_const (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) (c : ℝ) :
    realMean (fun p => f p - c) (hf.sub contDiff_const)
      (fun p n => congrArg (fun r => r - c) (hp p n)) = realMean f hf hp - c := by
  have heq : (fun q : Torus => ((ofRealPeriodic (fun p => f p - c)
      (hf.sub contDiff_const) (fun p n => congrArg (fun r => r - c) (hp p n))).val q).re) =
      fun q : Torus => ((ofRealPeriodic f hf hp).val q).re - c := by
    funext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    rfl
  unfold realMean
  rw [heq, integral_sub]
  · simp
  · exact (Complex.continuous_re.comp (ofRealPeriodic f hf hp).val.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact integrable_const c

theorem scalarMean_ofRealPeriodic (f : Plane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ p n, f (p + shift 1 n) = f p) :
    PeriodicInverseLaplacian.scalarMean (ofRealPeriodic f hf hp) = (realMean f hf hp : ℂ) := by
  have heq : (fun q : Torus => (ofRealPeriodic f hf hp).val q) =
      fun q : Torus => (((ofRealPeriodic f hf hp).val q).re : ℂ) := by
    funext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    rfl
  unfold PeriodicInverseLaplacian.scalarMean realMean
  conv_lhs => rw [heq]
  exact Complex.ofRealCLM.integral_comp_comm
    ((Complex.continuous_re.comp (ofRealPeriodic f hf hp).val.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end FlowAnalysis.ParametricHaarMean
