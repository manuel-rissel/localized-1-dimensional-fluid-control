module

public import Planar.SmoothReturn.Sections

/-! # Differentiation and bounds for integrals over a compact parameter set -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E F V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set V} {f : E × V → F}

attribute [local instance] Measure.Subtype.measureSpace

variable [MeasureSpace V] [BorelSpace V] [IsFiniteMeasureOnCompacts (volume : Measure V)]
  [CompleteSpace F]

omit [NormedSpace ℝ V] in
theorem finite_volume (hK : IsCompact K) : IsFiniteMeasure (volume : Measure K) := by
  constructor
  rw [Measure.Subtype.volume_def,comap_subtype_coe_apply hK.measurableSet,
    image_univ,Subtype.range_coe]
  exact hK.measure_lt_top

def integrate (hK : IsCompact K) : C(K,F) →L[ℝ] F := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ := finite_volume hK
  exact L1.integralCLM.comp (ContinuousMap.toLp 1 volume ℝ)

omit [NormedSpace ℝ V] in
theorem integrate_eq (hK : IsCompact K) (u : C(K,F)) : integrate hK u = ∫ t, u t := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ := finite_volume hK
  rw [show integrate hK u = L1.integralCLM (ContinuousMap.toLp 1 volume ℝ u) from rfl,
    ← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp volume u)

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem integrate_section (hK : IsCompact K) (h : Continuous f) :
    (fun x => ∫ v in K, f (x,v)) = integrate hK ∘ sectionMap K h := by
  funext x
  rw [Function.comp_apply,integrate_eq,← integral_subtype hK.measurableSet]
  rfl

theorem smooth_integral (hK : IsCompact K) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ v in K, f (x,v)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [integrate_section hK h.continuous]
  exact (integrate hK).contDiff.comp (section_smooth K h)

theorem iterated_integral (hK : IsCompact K) (h : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) (w : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => ∫ v in K, f (x,v)) x w =
      ∫ v in K, iteratedFDeriv ℝ n (fun y => f (y,v)) x w := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [integrate_section hK h.continuous,(integrate hK).iteratedFDeriv_comp_left
    (section_smooth K h).contDiffAt (by simp)]
  change integrate hK _ = _
  rw [integrate_eq,← integral_subtype hK.measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun t => section_iterated h x n w t)

theorem integral_bound (hK : IsCompact K) (h : ContDiff ℝ ∞ f) {n : ℕ} {x : E}
    {A : V → ℝ} (ha : IntegrableOn A K)
    (hb : ∀ v ∈ K, ‖iteratedFDeriv ℝ n (fun y => f (y,v)) x‖ ≤ A v) :
    ‖iteratedFDeriv ℝ n (fun x => ∫ v in K, f (x,v)) x‖ ≤ ∫ v in K, A v := by
  have hp : 0 ≤ ∫ v in K, A v := setIntegral_nonneg hK.measurableSet fun v hv =>
    (norm_nonneg _).trans (hb v hv)
  apply ContinuousMultilinearMap.opNorm_le_bound hp
  intro w
  rw [iterated_integral hK h,← integral_mul_const]
  apply norm_integral_le_of_norm_le (ha.mul_const _)
  filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
  exact ((iteratedFDeriv ℝ n (fun y => f (y,v)) x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hb v hv) (by positivity))

end Planar.Interior.SmoothReturn
