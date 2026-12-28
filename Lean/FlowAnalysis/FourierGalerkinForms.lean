module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinSpace
public import FlowAnalysis.RoughWeakTimeIntegral

@[expose] public section

/-!
# Genuine Navier--Stokes forms on the finite Fourier spaces

Every form here is obtained by applying the actual physical negative Laplacian
or projected transport and the genuine L2 orthogonal projection. Positivity and
skew symmetry are proved from the physical integration-by-parts identities.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinForms

open FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace PhysicalDriftLipschitz

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

/-- The inherited real L2 pairing is the real part of the complex L2 pairing.
Polarization avoids dependence on which equivalent real Hilbert instance is used. -/
theorem real_inner_eq_complex_re (u v : TorusL2) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) u v).symm

def underlyingZero : Sobolev ((0 : ℕ) : ℝ) →L[ℝ] TorusL2 :=
  (TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ

@[simp] theorem underlyingZero_apply (u : Sobolev ((0 : ℕ) : ℝ)) :
    underlyingZero u = u.val := rfl

/-- Actual physical Stokes operator, restricted and orthogonally projected. -/
def stokesVector (S : Finset Frequency) : Space S →L[ℝ] Space S :=
  LinearMap.toContinuousLinearMap
    (((project S).comp underlyingZero).toLinearMap.comp ((stokes 0).comp (fieldLinear S)))

@[simp] theorem stokesVector_apply (S : Finset Frequency) (u : Space S) :
    stokesVector S u = project S (stokes 0 (field S u)).val := rfl

def convectionVectorLinear (S : Finset Frequency) : Space S →ₗ[ℝ] Space S →ₗ[ℝ] Space S :=
  ((convection 0).compl₁₂ (fieldLinear S) (fieldLinear S)).compr₂
    ((project S).comp underlyingZero).toLinearMap

/-- Actual physical transport, restricted and orthogonally projected. -/
def convectionVector (S : Finset Frequency) : Space S →L[ℝ] Space S →L[ℝ] Space S :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (convectionVectorLinear S))

@[simp] theorem convectionVector_apply (S : Finset Frequency) (u v : Space S) :
    convectionVector S u v = project S (convection 0 (field S u) (field S v)).val := rfl

def diffusion (S : Finset Frequency) (ν : ℝ) : Space S →L[ℝ] Space S →L[ℝ] ℝ :=
  ν • ((innerSL ℝ).comp (stokesVector S))

def convectionForm (S : Finset Frequency) :
    Space S →L[ℝ] Space S →L[ℝ] Space S →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Space S) (Space S) (Space S →L[ℝ] ℝ)
    (innerSL ℝ)).comp (convectionVector S)

@[simp] theorem diffusion_apply (S : Finset Frequency) (ν : ℝ) (u v : Space S) :
    diffusion S ν u v =
      ν * (inner ℂ (stokes 0 (field S u)).val v.val).re := by
  change ν * inner ℝ (stokesVector S u) v = _
  rw [stokesVector_apply, inner_project, real_inner_eq_complex_re]

@[simp] theorem convectionForm_apply (S : Finset Frequency) (u v w : Space S) :
    convectionForm S u v w =
      (inner ℂ (convection 0 (field S u) (field S v)).val w.val).re := by
  change inner ℝ (convectionVector S u v) w = _
  rw [convectionVector_apply, inner_project, real_inner_eq_complex_re]

theorem diffusion_nonneg (S : Finset Frequency) {ν : ℝ} (hν : 0 ≤ ν) (u : Space S) :
    0 ≤ diffusion S ν u u := by
  rw [diffusion_apply, ← field_underlying S u 0]
  exact mul_nonneg hν (PhysicalEnergy.viscousSobolev_pairing_nonneg 0
    (field S u) (smooth _) (periodic _))

theorem convectionForm_skew (S : Finset Frequency) (u v w : Space S) :
    convectionForm S u v w = -convectionForm S u w v := by
  rw [convectionForm_apply, convectionForm_apply,
    ← field_underlying S w 0, ← field_underlying S v 0]
  have h := RoughWeakTimeIntegral.projected_transport_skew
    (field S u) (field S v) (field S w)
    (field_divergence S u) (field_divergence S v) (field_divergence S w)
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.zero_re] at hr
  exact eq_neg_of_add_eq_zero_left hr

theorem convectionForm_cancel (S : Finset Frequency) (u v : Space S) :
    convectionForm S u v v = 0 := by
  have h := convectionForm_skew S u v v
  linarith

def convectionBound (S : Finset Frequency) : ℝ :=
  SobolevProductEstimates.transportConstant 0 * ‖realizeMap S 2‖ ^ 2

theorem convectionBound_nonneg (S : Finset Frequency) : 0 ≤ convectionBound S :=
  mul_nonneg (SobolevProductEstimates.transportConstant_nonneg 0) (sq_nonneg _)

theorem convectionForm_norm_le (S : Finset Frequency) (u v : Space S) :
    ‖convectionForm S u v‖ ≤ convectionBound S * ‖u‖ * ‖v‖ := by
  change ‖innerSL ℝ (convectionVector S u v)‖ ≤ _
  rw [innerSL_apply_norm, convectionVector_apply]
  have hu := (realizeMap S 2).le_opNorm u
  have hv := (realizeMap S 2).le_opNorm v
  simp only [realizeMap_apply] at hu hv
  have hC := SobolevProductEstimates.transportConstant_nonneg 0
  calc
    _ ≤ ‖(convection 0 (field S u) (field S v)).val‖ := project_norm_le S _
    _ = ‖convection 0 (field S u) (field S v)‖ :=
      (SobolevScale.norm_eq_underlying_of_order_zero (by norm_num) _).symm
    _ ≤ SobolevProductEstimates.transportConstant 0 *
        ‖realize 2 (field S u)‖ * ‖realize 2 (field S v)‖ :=
      convection_norm_le 0 _ _
    _ ≤ SobolevProductEstimates.transportConstant 0 *
        (‖realizeMap S 2‖ * ‖u‖) * (‖realizeMap S 2‖ * ‖v‖) := by gcongr
    _ = _ := by unfold convectionBound; ring

/-- An actual L2 force is tested against Galerkin vectors. The norm estimate
is independent of the truncation and permits arbitrary nonzero mean forces. -/
def force (S : Finset Frequency) : TorusL2 →L[ℝ] Space S →L[ℝ] ℝ :=
  (innerSL ℝ).comp (project S)

@[simp] theorem force_apply (S : Finset Frequency) (f : TorusL2) (v : Space S) :
    force S f v = (inner ℂ f v.val).re := by
  change inner ℝ (project S f) v = _
  rw [inner_project, real_inner_eq_complex_re]

theorem force_norm_le (S : Finset Frequency) (f : TorusL2) : ‖force S f‖ ≤ ‖f‖ := by
  change ‖innerSL ℝ (project S f)‖ ≤ ‖f‖
  rw [innerSL_apply_norm]
  exact project_norm_le S f

end FlowAnalysis.FourierGalerkinForms
