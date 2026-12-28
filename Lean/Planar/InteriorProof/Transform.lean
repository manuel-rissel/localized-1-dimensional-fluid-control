module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropConvection
public import FlowAnalysis.CompactLaplacianIntegration
public import Mathlib.Analysis.Convolution

/-!
# Exponential testing of the translated interactions

The transform of a derivative has one minus sign from integration by
parts. Testing the translated response uses a reflected convolution
kernel, and consequently the opposite exponential weight on that factor.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Moments
open scoped Topology ContDiff Convolution

abbrev Dual := Plane →L[ℝ] ℝ

def weight (L : Dual) (x : Plane) := Real.exp (L x)

def transform (L : Dual) (f : Plane → ℝ) := ∫ x, weight L x * f x

def response (h f : Plane → ℝ) (z : Plane) := ∫ x, h x * f (x-z)

def symbol (L : Dual) := (L (1,0))^2 + (L (0,1))^2

variable {f g H : Plane → ℝ}

theorem weight_smooth (L : Dual) : ContDiff ℝ ∞ (weight L) := L.contDiff.exp

theorem integrable_weight (L : Dual) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => weight L x * f x) :=
  ((weight_smooth L).continuous.mul hf).integrable_of_hasCompactSupport hc.mul_left

theorem transform_neg (L : Dual) (hf : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, f x ≤ 0) (h₀ : f 0 < 0) : transform L f < 0 := by
  have hp : 0 < ∫ x, -(weight L x * f x) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Plane))
      (((weight_smooth L).continuous.mul hf).neg) (integrable_weight L hf hc).neg
    · intro x
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hn x))
    exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_ne_zero _) h₀.ne)
  rw [integral_neg,neg_pos] at hp
  exact hp

theorem part_compact (v : Plane) (hc : HasCompactSupport f) :
    HasCompactSupport (part v f) := hc.fderiv_apply ℝ v

theorem lap_compact (hc : HasCompactSupport f) : HasCompactSupport (lap f) :=
  (part_compact _ (part_compact _ hc)).add (part_compact _ (part_compact _ hc))

theorem transform_part (L : Dual) (v : Plane) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    transform L (part v f) = -(L v * transform L f) := by
  unfold transform part
  rw [FlowAnalysis.CompactLaplacianIntegration.integral_mul_directional
    _ _ (weight_smooth L) hf hc v,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hd := (L.hasFDerivAt (x := x)).exp
  have he : fderiv ℝ (weight L) x = _ := hd.fderiv
  rw [he]
  simp [weight]
  ring

theorem transform_lap (L : Dual) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    transform L (lap f) = symbol L * transform L f := by
  have hs (v : Plane) :
      Integrable (fun x => weight L x * part v (part v f) x) :=
    integrable_weight L (part_smooth _ (part_smooth _ hf)).continuous
      (part_compact _ (part_compact _ hc))
  have he : transform L (lap f) = transform L (part (1,0) (part (1,0) f)) +
      transform L (part (0,1) (part (0,1) f)) := by
    simp only [transform,lap,Pi.add_apply,mul_add]
    rw [integral_add (hs _) (hs _)]
  rw [he,transform_part L _ (part_smooth _ hf) (part_compact _ hc),
    transform_part L _ (part_smooth _ hf) (part_compact _ hc),
    transform_part L _ hf hc,transform_part L _ hf hc,symbol]
  ring

private theorem response_eq (h f : Plane → ℝ) :
    response h f = h ⋆ (fun x => f (-x)) := by
  funext z
  change (∫ x, h x * f (x-z)) = ∫ x, h x * f (-(z-x))
  simp only [neg_sub]

private theorem weighted_response (L : Dual) (h f : Plane → ℝ) :
    (fun z => weight L z * response h f z) =
      (fun x => weight L x * h x) ⋆ (fun x => weight L x * f (-x)) := by
  funext z
  change weight L z * (∫ x, h x * f (x-z)) =
    ∫ x, (weight L x * h x) * (weight L (z-x) * f (-(z-x)))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hw : weight L x * weight L (z-x) = weight L z := by
    rw [weight,weight,weight,← Real.exp_add,← map_add,add_sub_cancel]
  rw [neg_sub]
  calc
    _ = (weight L x * weight L (z-x)) * (h x * f (x-z)) := by rw [hw]
    _ = _ := by ring

theorem response_spec (L : Dual) (hi : LocallyIntegrable H volume)
    (hg : Continuous g) (hg' : HasCompactSupport g) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Continuous (response (H*g) f) ∧ HasCompactSupport (response (H*g) f) ∧
      transform L (response (H*g) f) = transform L (H*g) * transform (-L) f := by
  have hI : Integrable (H*g) := hi.integrable_smul_right_of_hasCompactSupport hg hg'
  have hJ : Integrable (fun x => weight L x * (H*g) x) := by
    have h := hi.integrable_smul_right_of_hasCompactSupport
      ((weight_smooth L).continuous.mul hg) hg'.mul_left
    exact h.congr (Eventually.of_forall fun x => by
      simp only [smul_eq_mul,Pi.mul_apply]
      ring)
  have hfm : Continuous (fun x => f (-x)) := hf.comp continuous_neg
  have hcm : HasCompactSupport (fun x => f (-x)) := hc.comp_homeomorph (Homeomorph.neg Plane)
  refine ⟨?_,?_,?_⟩
  · rw [response_eq]
    exact hcm.continuous_convolution_right _ hI.locallyIntegrable hfm
  · rw [response_eq]
    exact (show HasCompactSupport (H*g) from hg'.mul_left).convolution _ hcm
  · have hr : (∫ x, weight L x * f (-x)) = transform (-L) f := by
      rw [← integral_neg_eq_self]
      simp [transform,weight]
    unfold transform
    rw [weighted_response,integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hJ (integrable_weight L hfm hcm),hr]
    rfl

end Planar.Interior.Shifts
