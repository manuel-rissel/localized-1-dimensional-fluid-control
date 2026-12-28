module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalVectorCalculus

/-! # Directional detection on an open exterior

An annihilating covector forces an analytic divergence-free and curl-free
planar field to be constant. Locally its derivative is symmetric and
traceless, and hence either zero or invertible. -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ExteriorRigidity
open Set Filter FlowAnalysis PhysicalStress GlobalVectorCalculus
open scoped Topology

local notation "P" => (ℝ × ℝ)

def pairing (e : P) : P →L[ℝ] ℝ :=
  e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem derivative_zero {Y : P → P} {p e : P} (he : e ≠ 0)
    (hY : DifferentiableAt ℝ Y p) (hd : divergence Y p = 0)
    (hc : planarCurl Y p = 0)
    (hz : (pairing e ∘ Y) =ᶠ[𝓝 p] (fun _ => 0)) :
    fderiv ℝ Y p = 0 := by
  let L := fderiv ℝ Y p
  have hx : HasFDerivAt (fun q => (Y q).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hY.hasFDerivAt
  have hy : HasFDerivAt (fun q => (Y q).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hY.hasFDerivAt
  have h₁ : (L (1,0)).1 + (L (0,1)).2 = 0 := by
    unfold divergence directional at hd
    rw [hx.fderiv,hy.fderiv] at hd
    exact hd
  have h₂ : (L (1,0)).2 - (L (0,1)).1 = 0 := by
    unfold planarCurl directional at hc
    rw [hx.fderiv,hy.fderiv] at hc
    exact hc
  have hz' := hz.fderiv_eq (𝕜 := ℝ)
  rw [((pairing e).hasFDerivAt.comp p hY.hasFDerivAt).fderiv, fderiv_const_apply] at hz'
  have ht (v : P) : e.1 * (L v).1 + e.2 * (L v).2 = 0 :=
    DFunLike.congr_fun hz' v
  have hne : e.1 ^ 2 + e.2 ^ 2 ≠ 0 := by
    intro h
    apply he
    ext <;> simp <;> nlinarith [sq_nonneg e.1,sq_nonneg e.2]
  have ha : (L (1,0)).1 = 0 := by
    apply (mul_eq_zero.mp (show (e.1 ^ 2 + e.2 ^ 2) * (L (1,0)).1 = 0 from ?_)).resolve_left hne
    linear_combination e.1 * ht (1,0) - e.2 * ht (0,1) - e.1 * e.2 * h₂ + e.2 ^ 2 * h₁
  have hb : (L (1,0)).2 = 0 := by
    apply (mul_eq_zero.mp (show (e.1 ^ 2 + e.2 ^ 2) * (L (1,0)).2 = 0 from ?_)).resolve_left hne
    linear_combination e.2 * ht (1,0) + e.1 * ht (0,1) + e.1 ^ 2 * h₂ - e.1 * e.2 * h₁
  have hX : L (1,0) = 0 := Prod.ext ha hb
  have hY' : L (0,1) = 0 := Prod.ext (show (L (0,1)).1 = 0 by linarith)
    (show (L (0,1)).2 = 0 by linarith)
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  conv_lhs => rw [show v = v.1 • ((1,0) : P) + v.2 • ((0,1) : P) by ext <;> simp]
  rw [map_add,map_smul,map_smul,hX,hY',smul_zero,smul_zero,add_zero]

theorem constant {U : Set P} (ho : IsOpen U) (hU : IsPreconnected U)
    {Y : P → P} (hY : AnalyticOnNhd ℝ Y U)
    (hd : ∀ p ∈ U, divergence Y p = 0) (hc : ∀ p ∈ U, planarCurl Y p = 0)
    {p e : P} (hp : p ∈ U) (he : e ≠ 0)
    (hz : (pairing e ∘ Y) =ᶠ[𝓝 p] (fun _ => 0)) :
    ∃ c : P, ∀ x ∈ U, Y x = c := by
  have hall := ((pairing e).comp_analyticOnNhd hY).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hU hp hz
  apply ho.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hU
  · exact fun x hx => (hY x hx).differentiableAt.differentiableWithinAt
  · exact fun x hx => derivative_zero he (hY x hx).differentiableAt (hd x hx) (hc x hx)
      (Filter.eventuallyEq_of_mem (ho.mem_nhds hx) hall)

end ControlFoundations.ExteriorRigidity
