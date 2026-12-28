module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealCurl
public import FlowAnalysis.FlowSobolevGroup
public import FlowAnalysis.LinearizedVorticityCoupling

@[expose] public section

/-!
# Actual mean and scalar-coordinate invariants for characteristic vorticity

The functionals act on the genuine Sobolev functions. Haar-preserving flow
pullback preserves the mean. The full vorticity coupling applied to the
Biot--Savart velocity and any constant velocity has zero mean, by actual
periodic integration by parts. The coupling remains scalar encoded under
flow pullback. Each identity is extended from the actual smooth dense domain.
-/

noncomputable section

namespace FlowAnalysis.VorticityInvariants

open Set MeasureTheory TorusFourier TorusSobolev TorusSmooth SobolevLens
open RealSmoothSobolev PeriodicForwardFlow PeriodicFlowTorus FlowSobolevGroup
open CoreTransportSobolev PhysicalMean LocalTorusForcing FourierLeray

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- The actual complex vector Haar mean of the represented real field. -/
def meanCLM (m : ℕ) : Space m →L[ℝ] Coefficient :=
  (GlobalBackgroundEvolution.meanCLM (m : ℝ)).comp (ambient m)

@[simp] theorem meanCLM_apply (m : ℕ) (v : Space m) :
    meanCLM m v = mean v.val.val := rfl

@[simp] theorem meanCLM_ofSmooth (m : ℕ) (v : SmoothField) :
    meanCLM m (ofSmooth m v) = mean (realize m v).val := rfl

theorem meanCLM_ofSmooth_zero (m : ℕ) (v : SmoothField)
    (hv : physicalMean (v : Plane → Plane) = 0) : meanCLM m (ofSmooth m v) = 0 :=
  (physicalMean_zero_iff m v (smooth v) (periodic v)).mp hv

/-- The mean-preservation statement is first checked on actual physical fields. -/
theorem physicalMean_smoothPullback (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (v : SmoothField) :
    physicalMean (smoothPullback Z hdiv t v : Plane → Plane) = physicalMean v := by
  rw [physicalMean_eq_haar _ (smooth _) (periodic _),
    physicalMean_eq_haar _ (smooth v) (periodic v)]
  have he : quotient (smoothPullback Z hdiv t v) (smooth _) (periodic _) =
      (quotient v (smooth v) (periodic v)).comp
        ⟨torusFlow Z t, (torusFlowHomeomorph Z t).continuous⟩ := by
    apply ContinuousMap.ext
    intro q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    change (smoothPullback Z hdiv t v : Plane → Plane) p =
      quotient v (smooth v) (periodic v) (torusFlow Z t (toTorus p))
    rw [torusFlow_toTorus, quotient_toTorus, smoothPullback_apply]
  rw [he]
  exact PeriodicFlowTorusMeasure.torusFlow_integral_comp Z hdiv t
    (quotient v (smooth v) (periodic v))

theorem meanCLM_pullback_map (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ) :
    (meanCLM m).comp (FlowSobolevGroup.pullback Z hdiv m t) = meanCLM m := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer
    ((meanCLM m).continuous.comp (FlowSobolevGroup.pullback Z hdiv m t).continuous)
    (meanCLM m).continuous
  funext v
  simp only [Function.comp_apply, pullback_ofSmooth, meanCLM_ofSmooth]
  ext i
  fin_cases i
  · change mean (planarSobolev m _ _ _).val 0 = mean (planarSobolev m _ _ _).val 0
    rw [fourierMean_first, fourierMean_first, physicalMean_smoothPullback]
  · change mean (planarSobolev m _ _ _).val 1 = mean (planarSobolev m _ _ _).val 1
    rw [fourierMean_second, fourierMean_second, physicalMean_smoothPullback]

theorem meanCLM_pullback (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ) (v : Space m) :
    meanCLM m (FlowSobolevGroup.pullback Z hdiv m t v) = meanCLM m v := by
  have h := congrArg (fun T : Space m →L[ℝ] Coefficient => T v)
    (meanCLM_pullback_map Z hdiv m t)
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- The Biot--Savart velocity really has zero mean after completion. -/
theorem meanCLM_biot (m : ℕ) (v : Space m) :
    meanCLM (m + 1) (RealBiotSavart.biot m v) = 0 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · exact isClosed_eq ((meanCLM (m + 1)).continuous.comp (RealBiotSavart.biot m).continuous)
      continuous_const
  · intro u
    rw [RealBiotSavart.biot_ofSmooth]
    apply meanCLM_ofSmooth_zero
    exact RealCurl.physicalBiot_mean_zero u (smooth u) (periodic u)

theorem meanCLM_sameOrder_biot (m : ℕ) (v : Space m) :
    meanCLM m (RealBiotSavart.sameOrder m v) = 0 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · exact isClosed_eq ((meanCLM m).continuous.comp (RealBiotSavart.sameOrder m).continuous)
      continuous_const
  · intro u
    rw [RealBiotSavart.sameOrder_ofSmooth]
    apply meanCLM_ofSmooth_zero
    exact RealCurl.physicalBiot_mean_zero u (smooth u) (periodic u)

/-- The nonlocal vorticity coupling has zero mean on every reconstructed velocity. -/
theorem meanCLM_coupling_biot (U : SmoothField) (m : ℕ) (v : Space m) :
    meanCLM m (LinearizedVorticityCoupling.operator U m (RealBiotSavart.sameOrder m v)) = 0 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · exact isClosed_eq ((meanCLM m).continuous.comp
      ((LinearizedVorticityCoupling.operator U m).continuous.comp
        (RealBiotSavart.sameOrder m).continuous)) continuous_const
  · intro u
    rw [RealBiotSavart.sameOrder_ofSmooth, LinearizedVorticityCoupling.operator_ofSmooth]
    apply meanCLM_ofSmooth_zero
    apply LinearizedVorticityCoupling.smoothOperator_mean_zero
    exact RealCurl.physicalBiot_divergence u (smooth u) (periodic u)

theorem meanCLM_coupling_smooth (U v : SmoothField) (m : ℕ)
    (hdiv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) :
    meanCLM m (LinearizedVorticityCoupling.operator U m (ofSmooth m v)) = 0 := by
  rw [LinearizedVorticityCoupling.operator_ofSmooth]
  exact meanCLM_ofSmooth_zero m _
    (LinearizedVorticityCoupling.smoothOperator_mean_zero U v hdiv)

theorem meanCLM_coupling_biot_add_smooth (U v : SmoothField) (m : ℕ)
    (hdiv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) (w : Space m) :
    meanCLM m (LinearizedVorticityCoupling.operator U m
      (RealBiotSavart.sameOrder m w + ofSmooth m v)) = 0 := by
  rw [map_add, map_add, meanCLM_coupling_biot, meanCLM_coupling_smooth U v m hdiv, add_zero]

/-- The actual second scalar L² component, not merely its mean. -/
def secondCLM (m : ℕ) : Space m →L[ℝ] ScalarL2 :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ScalarL2) 1).comp (RealSobolevScale.toL2 m)

theorem secondCLM_ofSmooth_zero (m : ℕ) (v : SmoothField)
    (hv : ∀ x, ((v : Plane → Plane) x).2 = 0) : secondCLM m (ofSmooth m v) = 0 := by
  have he : (ofPeriodicPlanar v (smooth v) (periodic v) 1).val = 0 := by
    ext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    change (((v : Plane → Plane) p).2 : ℂ) = 0
    rw [hv, Complex.ofReal_zero]
  change ContinuousMap.toLp 2 volume ℂ (ofPeriodicPlanar v (smooth v) (periodic v) 1).val = 0
  rw [he, map_zero]

/-- Pullback of every coupling output remains scalar encoded. This is a
statement about the whole second L² function. -/
theorem secondCLM_pullback_coupling (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (U : SmoothField) (m : ℕ) (t : ℝ) (v : Space m) :
    secondCLM m (FlowSobolevGroup.pullback Z hdiv m t
      (LinearizedVorticityCoupling.operator U m v)) = 0 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · exact isClosed_eq ((secondCLM m).continuous.comp
      ((FlowSobolevGroup.pullback Z hdiv m t).continuous.comp
        (LinearizedVorticityCoupling.operator U m).continuous)) continuous_const
  · intro u
    rw [LinearizedVorticityCoupling.operator_ofSmooth, pullback_ofSmooth]
    apply secondCLM_ofSmooth_zero
    intro x
    rw [smoothPullback_apply, LinearizedVorticityCoupling.smoothOperator_apply]

end FlowAnalysis.VorticityInvariants
