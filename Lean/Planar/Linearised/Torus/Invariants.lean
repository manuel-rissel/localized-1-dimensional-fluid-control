module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Perturbation
public import Planar.Linearised.Pullback

/-! # The integral and constants for the periodic vorticity equation -/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open Planar.Extras.TorusCurl SobolevNorm
open scoped Topology ComplexConjugate ENNReal

variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
set_option maxHeartbeats 1500000

/-- Test the divergence equation for Kw with curl Y. The sign of the
curl and the normalization of the test are the physical ones. -/
theorem integral_nonlocal (h : SmoothPath S Y) (t : Time S) (w : Scalar) :
    (∫ q, (perturbation h).op t w q ∂haar) = 0 := by
  obtain ⟨φ, he⟩ := curl_test (h.slice t)
  have hc := planarCurl_contDiff (h.slice t)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => φ (toTorus x)) := by
    rw [he]
    exact Complex.ofRealCLM.contDiff.comp hc
  let v := K (encode w)
  let ψ : PeriodWeakDivergence.SmoothScalar period := ⟨φ,hφ⟩
  let f := fun (i : Fin 2) (q : Torus) =>
    conj (PeriodWeakDivergence.derivative period_pos ψ i q) * v i q
  have hi (i : Fin 2) : Integrable (f i) haar :=
    PeriodWeakDivergence.integrable_weakPairing_component period_pos v ψ i
  have hz : (∑ i, ∫ q, f i q ∂haar) = 0 := by
    simp only [f,physical_derivative]
    exact (K_velocity (encode_real w)).2 φ hφ
  rw [← integral_finsetSum _ (fun i _ => hi i)] at hz
  have ha : Integrable (fun q => ∑ i, f i q) haar :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hr := Complex.reCLM.integral_comp_comm ha
  rw [hz, map_zero] at hr
  refine (integral_congr_ae ?_).trans hr
  filter_upwards [perturbation_ae h t w] with q hq
  rw [hq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : PeriodWeakDivergence.derivative period_pos ψ i q =
      (curlGradient Y t i q : ℂ) := by
    rw [physical_derivative]
    change fderiv ℝ (fun x : Plane => φ (toTorus x)) _ _ = _
    rw [he]
    exact TorusSolenoidal.fderiv_complexify (hc.differentiable (by simp) _) _
  simp only [f, hd, Complex.conj_ofReal, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, v, mul_comm]

/-- Inverse curl removes constants, including nonzero scalar means. -/
theorem K_constant (c : ℝ) : K (encode (Lp.const 2 haar c)) = 0 := by
  let w := encode (Lp.const 2 haar c)
  have he : ∀ᵐ q ∂haar, w 0 q = (c : ℂ) := by
    filter_upwards [encode_zero (Lp.const 2 haar c), Lp.coeFn_const 2 haar c] with q hq hc
    exact hq.trans (congrArg Complex.ofReal hc)
  have hm (k : FourierLeray.Frequency) : modes w k 0 = if k = 0 then (c : ℂ) else 0 := by
    rw [modes, TorusFourier.fourier_integral,
      ← PeriodicInverseLaplacian.constantScalar_fourier]
    apply integral_congr_ae
    filter_upwards [PeriodL2.pullback_component_ae period_pos w 0,
      (PeriodFourier.torusScale_measurePreserving period_pos).quasiMeasurePreserving.ae he]
      with q hq hc
    erw [hq, hc]
    rfl
  apply modes_ext
  intro k
  have h0 : modes 0 k = 0 := by
    unfold modes
    erw [map_zero (PeriodL2.pullback period_pos), map_zero]
    rfl
  change modes (K w) k = _
  rw [modes_K, h0]
  by_cases hk : k = 0
  · subst k
    rw [VorticityFourier.biotMultiplier_zero_frequency, smul_zero]
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [hm, hk]

theorem nonlocal_constant (h : SmoothPath S Y) (t : Time S) (c : ℝ) :
    (perturbation h).op t (Lp.const 2 haar c) = 0 := by
  have he (i : Fin 2) : componentK i (Lp.const 2 haar c) = 0 := by
    unfold componentK
    simp only [ContinuousLinearMap.comp_apply, K_constant, map_zero]
  change product (coefficient h 0 t) (componentK 0 (Lp.const 2 haar c)) +
    product (coefficient h 1 t) (componentK 1 (Lp.const 2 haar c)) = 0
  rw [he, he, map_zero, map_zero, add_zero]

def average : Scalar →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 haar (1 : ℝ))

theorem average_eq (w : Scalar) : average w = ∫ q, w q ∂haar := by
  change inner ℝ (Lp.const 2 haar (1 : ℝ)) w = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 haar (1 : ℝ)] with q hq
  rw [hq]
  simp

theorem preserved_integral (F : Flow S haar) (h : SmoothPath S Y)
    (w : Scalar) (s t : Time S) :
    (∫ q, F.transport.run (perturbation h) w 0 (s,t) q ∂haar) = ∫ q, w q ∂haar := by
  rw [← average_eq, ← average_eq]
  apply Kernel.run_conservation
  · intro a b v
    rw [average_eq, average_eq, F.integral_eq]
  · intro a v
    rw [average_eq, integral_nonlocal]

theorem preserved_constant (F : Flow S haar) (h : SmoothPath S Y)
    (c : ℝ) (s t : Time S) :
    F.transport.run (perturbation h) (Lp.const 2 haar c) 0 (s,t) = Lp.const 2 haar c := by
  refine Kernel.run_fixed _ _ _ ?_ (fun a => nonlocal_constant h a c) s t
  intro a b
  apply Lp.ext
  refine (F.formula a b _).trans (EventuallyEq.trans ?_ (Lp.coeFn_const 2 haar c).symm)
  exact (Lp.coeFn_const 2 haar c).comp_tendsto (F.area b a).quasiMeasurePreserving.tendsto_ae

end Planar.Linearised.Periodic
