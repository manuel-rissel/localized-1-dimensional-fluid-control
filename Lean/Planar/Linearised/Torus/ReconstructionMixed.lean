module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionHodge
public import FlowAnalysis.LinearizedVorticityOperator
public import FlowAnalysis.SmoothVelocityHodge
public import FlowAnalysis.VortexTransport
public import ControlFoundations.ForceProjection

/-! # The projected mixed transport on the physical torus

For smooth solenoidal input fields, the divergence of the mixed stress
has zero mean. Therefore the inverse curl of its scalar curl is precisely
its Leray projection. All quantities in the conclusion use period 2π.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusCurl (K)
open RealSmoothSobolev (SmoothField ofSmooth smooth periodic realize)
open GlobalVectorCalculus (planarCurl)
open PhysicalStress (stressDivergence mixedStress)
open LinearizedVorticityOperator (mixed)
open CoreTransportSobolev (physicalMixed)
open ForceProjection (project)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

private def spatialField (Y : C(Torus,Plane)) (hY : IsSmooth Y) : PeriodGeometry.Field period :=
  ⟨lift Y, hY, fun p n => congrArg Y (PeriodGeometry.toTorus_shift period p n)⟩

private def normalizedField (Y : C(Torus,Plane)) (hY : IsSmooth Y) : SmoothField :=
  (PeriodGeometry.rescale period_pos).symm (spatialField Y hY)

private theorem normalized_div (Y : C(Torus,Plane)) (hY : IsSmooth Y)
    (hYd : ∀ x, divergence (lift Y) x = 0) (x : Plane) :
    PhysicalStress.divergence (normalizedField Y hY) x = 0 := by
  have h := PeriodDifferential.divergence_rescale period_pos (normalizedField Y hY) (period • x)
  rw [normalizedField, LinearEquiv.apply_symm_apply, inv_smul_smul₀ period_pos.ne'] at h
  exact h.symm.trans (hYd _)

def stressField (Y k : C(Torus,Plane)) (hY : IsSmooth Y) (hk : IsSmooth k) :
    PeriodGeometry.Field period :=
  ⟨stressDivergence (mixedStress (lift Y) (lift k)),
    PhysicalStress.stressDivergence_contDiff (VortexTransport.mixedStress_contDiff hY hk),
    PhysicalStress.stressDivergence_shift (by
      intro e p n
      unfold mixedStress
      have hu : lift Y (p + Periodization.shift period n) = lift Y p :=
        congrArg Y (PeriodGeometry.toTorus_shift period p n)
      have hv : lift k (p + Periodization.shift period n) = lift k p :=
        congrArg k (PeriodGeometry.toTorus_shift period p n)
      rw [hu,hv])⟩

def mixedField (Y k : C(Torus,Plane)) (hY : IsSmooth Y) (hk : IsSmooth k) : C(Torus,Plane) :=
  PeriodGeometry.quotient period_pos (stressField Y k hY hk)

theorem mixedField_lift (Y k : C(Torus,Plane)) (hY : IsSmooth Y) (hk : IsSmooth k) :
    lift (mixedField Y k hY hk) = stressDivergence (mixedStress (lift Y) (lift k)) :=
  funext (PeriodGeometry.quotient_toTorus period_pos (stressField Y k hY hk))

private def raw (u v : SmoothField) : SmoothField :=
  ⟨physicalMixed u v, CoreTransportSobolev.physicalMixed_contDiff (smooth u) (smooth v),
    CoreTransportSobolev.physicalMixed_periodic (periodic u) (periodic v)⟩

private theorem raw_rescale (Y k : C(Torus,Plane)) (hY : IsSmooth Y) (hk : IsSmooth k)
    (hYd : ∀ x, divergence (lift Y) x = 0) (hkd : ∀ x, divergence (lift k) x = 0) :
    stressDivergence (mixedStress (lift Y) (lift k)) =
      (PeriodGeometry.rescale period_pos (raw (normalizedField Y hY) (normalizedField k hk)) :
        Plane → Plane) := by
  funext x
  have h₁ := PeriodDifferential.transport_rescale period_pos
    (normalizedField Y hY) (normalizedField k hk) x
  have h₂ := PeriodDifferential.transport_rescale period_pos
    (normalizedField k hk) (normalizedField Y hY) x
  rw [normalizedField, normalizedField, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at h₁ h₂
  rw [PhysicalStress.mixedStress_divergence_of_solenoidal
    ((show ContDiff ℝ (⊤ : ℕ∞) (lift Y) from hY).differentiable (by simp) x)
    ((show ContDiff ℝ (⊤ : ℕ∞) (lift k) from hk).differentiable (by simp) x) (hYd x) (hkd x)]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (smul_add period _ _).symm

theorem rescaled_class (b : C(Torus,Plane)) (z : SmoothField)
    (hb : lift b = (PeriodGeometry.rescale period_pos z : Plane → Plane)) :
    toL2 b = physical 1 (ofSmooth 1 (period • z)) := by
  ext1 i
  apply Lp.ext
  filter_upwards [Momentum.toL2_component_ae b i,
    physical_ofSmooth_ae 1 (period • z) i] with q hq hp
  have hr : toTorus (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  have he := congrFun hb (representative q)
  rw [lift,hr] at he
  rw [hq,hp,he]
  rfl

private theorem raw_project (u v : SmoothField) :
    project (physical 1 (ofSmooth 1 (period • raw u v))) =
    physical 1 (ofSmooth 1 (period • mixed u v)) := by
  apply (PeriodL2.pullback period_pos).injective
  rw [ForceProjection.pullback_project, physical_pullback, physical_pullback,
    RealSmoothSobolev.ofSmooth_coe, RealSmoothSobolev.ofSmooth_coe, map_smul, map_smul,
    LinearizedVorticityOperator.realize_mixed]
  exact (TorusFourier.leray.restrictScalars ℝ).map_smul period (realize 1 (raw u v)).val

private theorem raw_curl (u v : SmoothField) (c : Scalar)
    (hc : ∀ᵐ q ∂haar, c q = planarCurl
      (PeriodGeometry.rescale period_pos (raw u v)) (representative q)) :
    encode c = physical 0 (ofSmooth 0 (RealCurl.smoothOperator (mixed u v))) := by
  have he : planarCurl (mixed u v) = planarCurl (raw u v) :=
    LinearizedVorticity.planarCurl_smoothLerayPhysical (raw u v) (smooth _) (periodic _)
  ext1 i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · apply Lp.ext
    filter_upwards [encode_zero c, hc, physical_ofSmooth_ae 0
      (RealCurl.smoothOperator (mixed u v)) 0] with q hq h hp
    rw [hq, h, hp, physical_curl, ← he]
    rfl
  · rw [encode_one]
    apply Lp.ext
    filter_upwards [physical_ofSmooth_ae 0 (RealCurl.smoothOperator (mixed u v)) 1,
      Lp.coeFn_zero ℂ 2 haar] with q hp hz
    rw [hp, hz]
    exact Complex.ofReal_zero.symm

theorem projected_mixed_eq_K (Y k : C(Torus,Plane)) (hY : IsSmooth Y) (hk : IsSmooth k)
    (hYd : ∀ x, divergence (lift Y) x = 0) (hkd : ∀ x, divergence (lift k) x = 0)
    (c : Scalar) (hc : ∀ᵐ q ∂haar, c q =
      planarCurl (stressDivergence (mixedStress (lift Y) (lift k))) (representative q)) :
    project (toL2 (mixedField Y k hY hk)) = K (encode c) := by
  let u := normalizedField Y hY
  let v := normalizedField k hk
  have hr := raw_rescale Y k hY hk hYd hkd
  rw [hr] at hc
  have hinv : RealBiotSavart.field (RealCurl.smoothOperator (mixed u v)) = mixed u v :=
    SmoothVelocityHodge.biot_curl _ (LinearizedVorticityOperator.mixed_divergence u v)
      (LinearizedVorticityOperator.mixed_mean_zero u v (normalized_div Y hY hYd)
        (normalized_div k hk hkd))
  rw [rescaled_class _ (raw u v) ((mixedField_lift Y k hY hk).trans hr), raw_project,
    raw_curl u v c hc, smooth_K, hinv]

end Planar.Linearised.Periodic
