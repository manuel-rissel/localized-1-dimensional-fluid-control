module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Scale
public import FlowAnalysis.SobolevSmoothReconstruction
public import FlowAnalysis.PeriodDifferential

/-! # Continuous and smooth physical representatives

The real H² representative is a continuous linear function of the state.
Fourier synthesis produces a single smooth representative when the same
state belongs to every Sobolev order. Both statements use the physical
torus of period 2π.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense smoothEquiv inclusion)
open SobolevSmoothReconstruction (physicalRepresentative physicalRepresentative_contDiff
  physicalRepresentative_periodic physicalRepresentative_underlying)
open scoped ContDiff
set_option maxHeartbeats 1200000

def sample (v : SmoothField) : C(Torus, ℝ) :=
  let u := SobolevLens.ofPeriodicPlanar v (RealSmoothSobolev.smooth v)
    (RealSmoothSobolev.periodic v)
  ⟨fun q => ((u 0).val ((PeriodGeometry.torusScale period_pos).symm q)).re,
    Complex.continuous_re.comp ((u 0).val.continuous.comp
      (PeriodGeometry.torusScale period_pos).symm.continuous)⟩

private theorem sample_apply (v : SmoothField) (x : Plane) :
    sample v (toTorus x) = ((v : Plane → Plane) (period⁻¹ • x)).1 := by
  change sample v (PeriodGeometry.toTorus period x) = _
  simp only [sample, ContinuousMap.coe_mk, PeriodGeometry.torusScale_symm_toTorus]
  rfl

def sampleLinear : SmoothField →ₗ[ℝ] C(Torus, ℝ) where
  toFun := sample
  map_add' u v := by
    ext q
    obtain ⟨x, rfl⟩ := PeriodGeometry.toTorus_surjective period q
    change sample (u + v) (toTorus x) = sample u (toTorus x) + sample v (toTorus x)
    rw [sample_apply, sample_apply, sample_apply]
    rfl
  map_smul' c u := by
    ext q
    obtain ⟨x, rfl⟩ := PeriodGeometry.toTorus_surjective period q
    change sample (c • u) (toTorus x) = c • sample u (toTorus x)
    rw [sample_apply, sample_apply]
    rfl

private theorem sample_bound (v : SmoothField) :
    ‖sample v‖ ≤ SobolevProduct.embeddingConstant * ‖ofSmooth 2 v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg SobolevProduct.embeddingConstant_nonneg
    (norm_nonneg _))).mpr
  intro q
  let u := SobolevLens.ofPeriodicPlanar v (RealSmoothSobolev.smooth v)
    (RealSmoothSobolev.periodic v)
  let p := (PeriodGeometry.torusScale period_pos).symm q
  exact (Complex.abs_re_le_norm ((u 0).val p)).trans
    (SobolevProduct.smooth_component_norm_le u 0 p)

def sampleOnImage : RealSmoothSobolev.smoothImage 2 →L[ℝ] C(Torus, ℝ) :=
  (sampleLinear.comp (smoothEquiv 2).symm.toLinearMap).mkContinuous
    SobolevProduct.embeddingConstant (fun v => by
      have he : ofSmooth 2 ((smoothEquiv 2).symm v) = inclusion 2 v :=
        congrArg (inclusion 2) ((smoothEquiv 2).apply_symm_apply v)
      have h := sample_bound ((smoothEquiv 2).symm v)
      rw [he, (inclusion 2).norm_map] at h
      exact h)

/-- The continuous scalar representative, as a bounded real-linear
map from H². -/
def readScalar : Space 2 →L[ℝ] C(Torus, ℝ) :=
  sampleOnImage.extend (inclusion 2).toContinuousLinearMap

theorem readScalar_lift (v : SmoothField) :
    scalarLift (readScalar (ofSmooth 2 v)) =
      fun x => ((v : Plane → Plane) (period⁻¹ • x)).1 := by
  have he : readScalar (ofSmooth 2 v) = sample v := by
    refine (sampleOnImage.extend_eq (e := (inclusion 2).toContinuousLinearMap)
      (RealSmoothSobolev.inclusion_dense 2) (inclusion 2).isometry.isUniformInducing
      (smoothEquiv 2 v)).trans ?_
    change sample ((smoothEquiv 2).symm (smoothEquiv 2 v)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact funext (sample_apply v)

theorem readScalar_ae (v : Space 2) :
    ⇑(readScalar v) =ᵐ[haar] ⇑(scalar 2 v) := by
  let J := ContinuousMap.toLp 2 haar ℝ (E := ℝ)
  have he : J (readScalar v) = scalar 2 v := by
    refine (ofSmooth_dense 2).induction_on v ?_ ?_
    · exact isClosed_eq (J.continuous.comp readScalar.continuous) (scalar 2).continuous
    · intro u
      apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar
        (readScalar (ofSmooth 2 u)), scalar_ae 2 (ofSmooth 2 u), physical_ofSmooth_ae 2 u 0]
        with q hq hs hp
      have hr : toTorus (representative q) = q := by
        funext i
        fin_cases i <;> exact Quotient.out_eq _
      have h := congrFun (readScalar_lift u) (representative q)
      rw [scalarLift, hr] at h
      rw [hq, hs, hp, h]
      rfl
  rw [← he]
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (readScalar v)).symm

/-- A single smooth field realizes the encoded scalar in *every*
Sobolev order. No pointwise input representative is needed. -/
theorem smooth_field (w : Scalar) (hw : ∀ m, MemHs m (encode w)) :
    ∃ u : SmoothField, ∀ m, physical m (ofSmooth m u) = encode w := by
  let v := PeriodL2.pullback period_pos (encode w)
  have hv (m : ℕ) : TorusSobolev.HasOrder m v :=
    (SobolevNorm.memHs_iff_subspace m _).mp (hw m)
  have hr : TorusReal.IsReal v := (PeriodL2.isReal_pullback_iff period_pos _).mpr (encode_real w)
  let u : SmoothField :=
    ⟨physicalRepresentative v hv, physicalRepresentative_contDiff v hv,
      physicalRepresentative_periodic v hv⟩
  refine ⟨u, fun m => ?_⟩
  apply (PeriodL2.pullback period_pos).injective
  rw [physical_pullback]
  exact physicalRepresentative_underlying v hv hr

theorem reconstruct_scalar (w : Scalar) (hw : ∀ m, MemHs m (encode w)) :
    ∃ f : C(Torus, ℝ), (⇑f =ᵐ[haar] ⇑w) ∧ ContDiff ℝ ∞ (scalarLift f) := by
  obtain ⟨u, hu⟩ := smooth_field w hw
  refine ⟨readScalar (ofSmooth 2 u), ?_, ?_⟩
  · rw [← scalar_encode 2 (hu 2)]
    exact readScalar_ae _
  · rw [readScalar_lift]
    exact (RealSmoothSobolev.smooth u).fst.comp ((contDiff_const (c := period⁻¹)).smul contDiff_id)

end Planar.Linearised.Periodic
