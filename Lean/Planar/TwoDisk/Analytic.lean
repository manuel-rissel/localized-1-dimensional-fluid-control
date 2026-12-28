module

public import Planar.InteriorProof.Local
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Analyticity of the real exponential transform -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments
attribute [local instance] Measure.Subtype.measureSpace
variable {f g k H : Plane → ℝ}

/-- Restrict linear functionals to the compact support and exponentiate
in the continuous function algebra. Integration is a bounded linear map
on that algebra. This avoids any formal exchange of an infinite series
with a plane integral. -/
theorem analytic_transform (hf : Continuous f) (hc : HasCompactSupport f) :
    AnalyticOnNhd ℝ (fun L => transform L f) univ := by
  let K := tsupport f
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : IsFiniteMeasure (volume : Measure K) := by
    constructor
    rw [Measure.Subtype.volume_def,comap_subtype_coe_apply hK,image_univ,Subtype.range_coe]
    exact hc.measure_lt_top
  let A : Dual →ₗ[ℝ] C(K,ℝ) := {
    toFun := fun L => ⟨fun x => L x,L.continuous.comp continuous_subtype_val⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let B := A.toContinuousLinearMap
  let F : C(K,ℝ) := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  let J : C(K,ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 volume ℝ)
  have hJ (G : C(K,ℝ)) : J G = ∫ x, G x := by
    rw [show J G = L1.integralCLM (ContinuousMap.toLp 1 volume ℝ G) from rfl,
      ← L1.integral_eq,L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp volume G)
  have he : (fun L => transform L f) =
      fun L => J (NormedSpace.exp (B L) * F) := by
    funext L
    rw [hJ,transform,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun _ h => by rw [image_eq_zero_of_notMem_tsupport h,mul_zero]),← integral_subtype hK]
    apply integral_congr_ae
    filter_upwards with x
    have hx := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
      (ContinuousMap.evalCLM ℝ (M := ℝ) x).continuous (B L)
    rw [weight,Real.exp_eq_exp_ℝ]
    exact congrArg (fun a : ℝ => a * f x) hx.symm
  rw [he]
  intro L _
  exact (J.analyticAt _).comp (((NormedSpace.exp_analytic (𝕂 := ℝ) (B L)).comp
    (B.analyticAt L)).mul (analyticAt_const (v := F)))

/-- Vanishing of the exponential moments near a single weight suffices. -/
theorem unique_near (hf : Continuous f) (hc : HasCompactSupport f)
    {L : Dual} (h : ∀ᶠ M in 𝓝 L, transform M f = 0) : f = 0 := by
  apply exp_unique hf hc
  exact fun M => (analytic_transform hf hc).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ L) h (mem_univ M)

end Planar.Interior.TwoDisk
