module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionCorrection
public import FlowAnalysis.RealCurl
public import FlowAnalysis.RealBiotSavart
public import ControlFoundations.Momentum

/-! # Physical divergence, mean and curl of the reconstructed velocity

The multiplier discards the constant mode. This is reflected in the
pointwise curl formula even for vorticities of nonzero mean.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusCurl (K K_velocity K_mean modes_K modes_ext)
open RealSmoothSobolev (SmoothField ofSmooth smooth periodic realize)
open GlobalVectorCalculus (planarCurl)
open SobolevNorm VorticityFourier
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 700000

theorem smooth_K (u : SmoothField) :
    K (physical 0 (ofSmooth 0 u)) =
      physical 1 (ofSmooth 1 (period • RealBiotSavart.field u)) := by
  apply modes_ext
  intro k
  rw [modes_K]
  unfold modes
  rw [physical_pullback, physical_pullback, RealSmoothSobolev.ofSmooth_coe,
    RealSmoothSobolev.ofSmooth_coe, (realize 1).map_smul]
  have h : realize 1 (RealBiotSavart.field u) =
      SmoothVorticity.biotNat 0 (realize 0 u) := RealBiotSavart.realize_field 0 u
  rw [h]
  change _ = TorusFourier.fourier (period • (SmoothVorticity.biotNat 0 (realize 0 u)).val) k
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) period (SmoothVorticity.biotNat 0 (realize 0 u)).val,
    map_smul, lp.coeFn_smul, Pi.smul_apply,
    SmoothVorticity.biotNat_fourier]
  rfl

theorem physical_curl (v : SmoothField) (p : Plane) :
    planarCurl (PeriodGeometry.rescale period_pos v) p =
      planarCurl v (period⁻¹ • p) := by
  unfold planarCurl PhysicalStress.directional
  change fderiv ℝ (fun x => period * ((v : Plane → Plane) (period⁻¹ • x)).2) p (1,0) -
    fderiv ℝ (fun x => period * ((v : Plane → Plane) (period⁻¹ • x)).1) p (0,1) = _
  rw [PeriodDifferential.fderiv_scalar_scale_apply ((smooth v).snd.differentiable (by simp)),
    PeriodDifferential.fderiv_scalar_scale_apply ((smooth v).fst.differentiable (by simp)),
    mul_inv_cancel₀ period_pos.ne',one_mul,one_mul]

private theorem scalar_mean (w : C(Torus,ℝ)) (W : Scalar) (he : ⇑W =ᵐ[haar] ⇑w)
    (u : SmoothField) (hu : physical 0 (ofSmooth 0 u) = encode W) :
    (PhysicalMean.physicalMean u).1 = ∫ q, w q ∂haar := by
  apply Complex.ofReal_injective
  have h := PhysicalMean.fourierMean_first 0 u (smooth u) (periodic u)
  change TorusFourier.mean (ofSmooth 0 u).val.val 0 = _ at h
  rw [← physical_pullback, hu] at h
  refine h.symm.trans ((congrArg (fun z : FourierLeray.Coefficient => z 0)
    (PeriodL2.mean_pullback period_pos (encode W)).symm).trans ?_)
  change (∫ q, encode W 0 q ∂haar) = _
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [encode_zero W, he] with q h₁ h₂
  rw [h₁, h₂]

private theorem continuous_K (W : Scalar) (k : C(Torus,Plane))
    (hk : ∀ i, ∀ᵐ q ∂haar, (K (encode W) i q).re = component (k q) i) :
    toL2 k = K (encode W) := by
  ext1 i
  apply Lp.ext
  filter_upwards [Momentum.toL2_component_ae k i, hk i,
    (K_velocity (encode_real W)).1 i] with q hq hi hc
  rw [hq, ← hi, Complex.conj_eq_iff_re.mp hc]

private theorem velocity_rescaled (W : Scalar) (k : C(Torus,Plane))
    (hk : ∀ i, ∀ᵐ q ∂haar, (K (encode W) i q).re = component (k q) i)
    (u : SmoothField) (hu : physical 0 (ofSmooth 0 u) = encode W) :
    lift k = (PeriodGeometry.rescale period_pos (RealBiotSavart.field u) : Plane → Plane) := by
  let g := RealBiotSavart.field u
  let v : SmoothField := period • g
  have hK : K (encode W) = physical 1 (ofSmooth 1 v) := by
    rw [← hu]
    exact smooth_K u
  let V := PeriodGeometry.rescale period_pos g
  let ψ := PeriodGeometry.quotient period_pos V
  have hψ (x : Plane) : ψ (toTorus x) = (v : Plane → Plane) (period⁻¹ • x) :=
    PeriodGeometry.quotient_toTorus period_pos V x
  have hcomp (i : Fin 2) : ∀ᵐ q ∂haar, component (k q) i = component (ψ q) i := by
    filter_upwards [hk i, physical_ofSmooth_ae 1 v i] with q hq hp
    have hr : toTorus (representative q) = q := by
      funext j
      fin_cases j <;> exact Quotient.out_eq _
    have hh := hψ (representative q)
    rw [hr] at hh
    rw [← hq, hK, hp, hh]
    rfl
  have hkir : ⇑k = ⇑ψ := by
    apply eq_of_haar k.continuous ψ.continuous
    filter_upwards [hcomp 0, hcomp 1] with q h₀ h₁
    exact Prod.ext h₀ h₁
  funext x
  rw [lift, hkir]
  exact PeriodGeometry.quotient_toTorus period_pos V x

theorem velocity_hodge (w : C(Torus,ℝ)) (hw : ContDiff ℝ ∞ (scalarLift w))
    (k : C(Torus,Plane))
    (hk : ∀ i, ∀ᵐ q ∂haar, (K (encode (w.toLp 2 haar ℝ)) i q).re = component (k q) i) :
    toL2 k = K (encode (w.toLp 2 haar ℝ)) ∧ mean (toL2 k) = 0 ∧
      (∀ x, divergence (lift k) x = 0) ∧
      ∀ x, planarCurl (lift k) x = scalarLift w x - ∫ q, w q ∂haar := by
  let W := w.toLp 2 haar ℝ
  have he : ⇑W =ᵐ[haar] ⇑w := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar w
  obtain ⟨u, hu⟩ := smooth_field W ((scalar_smooth_iff W).mp ⟨w, he.symm, hw⟩)
  have hf : ⇑(readScalar (ofSmooth 2 u)) = ⇑w := by
    apply eq_of_haar (readScalar _).continuous w.continuous
    have h := readScalar_ae (ofSmooth 2 u)
    rw [scalar_encode 2 (hu 2)] at h
    exact h.trans he
  have hv (x : Plane) : ((u : Plane → Plane) (period⁻¹ • x)).1 = scalarLift w x :=
    (congrFun (readScalar_lift u) x).symm.trans (congrFun hf (toTorus x))
  have hm := scalar_mean w W he u (hu 0)
  have hL := continuous_K W k hk
  refine ⟨hL, by rw [hL, K_mean], ?_, ?_⟩
  · intro x
    rw [velocity_rescaled W k hk u (hu 0)]
    exact (PeriodDifferential.divergence_rescale period_pos (RealBiotSavart.field u) x).trans
      (RealCurl.physicalBiot_divergence u (smooth u) (periodic u) _)
  · intro x
    rw [velocity_rescaled W k hk u (hu 0), physical_curl]
    exact (RealCurl.physicalBiot_curl u (smooth u) (periodic u) _).trans (by rw [hv, hm])

end Planar.Linearised.Periodic
