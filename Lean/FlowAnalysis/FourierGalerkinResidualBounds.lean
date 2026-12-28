module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinCauchy
public import FlowAnalysis.SobolevFourierTail

@[expose] public section

/-!
# Vanishing physical Galerkin residuals at every spatial order

One more Sobolev derivative controls a discarded Fourier tail. The actual
transport estimate therefore turns a uniform velocity H^(m+3) bound and
force H^(m+1) bound into a uniformly vanishing residual in H^m. At order zero
this supplies the forcing convergence in the proved L2 Cauchy criterion.

The finite ODE also makes its physical right-hand side continuous at every
spatial order. This uses the finite-space bilinear operator and only actual
L2 continuity of the original force.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinResidualBounds

open Set Filter FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinEvolution
open FourierGalerkinResidual PhysicalSobolevLowering SobolevProductEstimates
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

theorem norm_defect_le (m : ℕ) (u f : SmoothField) :
    ‖realize m (defect u f)‖ ≤
      transportConstant m * ‖realize (m + 2) u‖ ^ 2 + ‖realize m f‖ := by
  rw [realize_defect]
  calc
    _ ≤ ‖PhysicalDriftLipschitz.convection m u u‖ +
        ‖projection (m : ℝ) (realize m f)‖ := norm_sub_le _ _
    _ ≤ transportConstant m * ‖realize (m + 2) u‖ * ‖realize (m + 2) u‖ +
        ‖realize m f‖ := add_le_add (PhysicalDriftLipschitz.convection_norm_le m u u)
      (TorusSobolev.projection_norm_le (m : ℝ) (realize m f))
    _ = _ := by ring

/-- The cutoff error has an explicit inverse-radius rate in every actual Hm norm. -/
theorem norm_residual_le (N m : ℕ) (u : Space (SobolevFourierTail.box N)) (f : SmoothField) :
    ‖realize m (residual (SobolevFourierTail.box N) u f)‖ ≤
      ((N : ℝ) + 1)⁻¹ * (transportConstant (m + 1) *
        ‖realize (m + 3) (field (SobolevFourierTail.box N) u)‖ ^ 2 +
        ‖realize (m + 1) f‖) := by
  rw [realize_residual]
  have ht := SobolevFourierTail.symmetric_tail_norm_le (s := (m : ℝ)) N
    (realize m (defect (field (SobolevFourierTail.box N) u) f))
  rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl] at ht
  specialize ht (realize (m + 1) (defect (field (SobolevFourierTail.box N) u) f))
    (by simp only [realize_underlying])
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    norm_defect_le (m + 1) (field (SobolevFourierTail.box N) u) f

/-- No compactness choice is needed: the actual residuals converge uniformly
in Hm over any parameter set with the indicated next-order bounds. -/
theorem residual_tendstoUniformlyOn {α : Type*} (m : ℕ) {A : Set α} {U F : ℝ}
    (u : ∀ N, α → Space (SobolevFourierTail.box N)) (f : α → SmoothField)
    (hu : ∀ N x, x ∈ A → ‖realize (m + 3) (field (SobolevFourierTail.box N) (u N x))‖ ≤ U)
    (hf : ∀ x, x ∈ A → ‖realize (m + 1) (f x)‖ ≤ F) :
    TendstoUniformlyOn
      (fun N x => realize m (residual (SobolevFourierTail.box N) (u N x) (f x)))
      (fun _ => 0) atTop A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ *
      (transportConstant (m + 1) * U ^ 2 + F)) atTop (𝓝 0) := by
    simpa only [zero_mul] using SobolevFourierTail.inverse_radius_tendsto_zero.mul_const
      (transportConstant (m + 1) * U ^ 2 + F)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN
  intro x hx
  rw [dist_zero_left]
  apply lt_of_le_of_lt (norm_residual_le N m (u N x) (f x))
  apply lt_of_le_of_lt _ hN
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hu N x hx) 2) (transportConstant_nonneg (m + 1)))
    (hf x hx)

theorem residual_underlying_tendstoUniformlyOn {α : Type*} {A : Set α} {U F : ℝ}
    (u : ∀ N, α → Space (SobolevFourierTail.box N)) (f : α → SmoothField)
    (hu : ∀ N x, x ∈ A → ‖realize 3 (field (SobolevFourierTail.box N) (u N x))‖ ≤ U)
    (hf : ∀ x, x ∈ A → ‖realize 1 (f x)‖ ≤ F) :
    TendstoUniformlyOn
      (fun N x => (realize 0 (residual (SobolevFourierTail.box N) (u N x) (f x))).val)
      (fun _ => (0 : TorusL2)) atTop A := by
  exact (underlyingZero.uniformContinuous.comp_tendstoUniformlyOn
    (residual_tendstoUniformlyOn 0 u f hu hf))

/-- The complete physical forces, including the actual Galerkin residuals,
converge uniformly to the original force in every stated Sobolev order. -/
theorem force_tendstoUniformlyOn {α : Type*} (m : ℕ) {A : Set α} {U F : ℝ}
    (u : ∀ N, α → Space (SobolevFourierTail.box N)) (f : α → SmoothField)
    (hu : ∀ N x, x ∈ A → ‖realize (m + 3) (field (SobolevFourierTail.box N) (u N x))‖ ≤ U)
    (hf : ∀ x, x ∈ A → ‖realize (m + 1) (f x)‖ ≤ F) :
    TendstoUniformlyOn
      (fun N x => realize m (f x + residual (SobolevFourierTail.box N) (u N x) (f x)))
      (fun x => realize m (f x)) atTop A := by
  have hr := residual_tendstoUniformlyOn m u f hu hf
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hr ε hε] with N hN
  intro x hx
  rw [map_add, dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  simpa only [dist_zero_left] using hN x hx

theorem continuousOn_finiteRhs (S : Finset Frequency) (ν : ℝ)
    {A : Set ℝ} (u : ℝ → Space S) (f : ℝ → TorusL2)
    (hu : ContinuousOn u A) (hf : ContinuousOn f A) :
    ContinuousOn (fun t => physicalRhs S ν f t (u t)) A := by
  have hp := (project S).continuous.comp_continuousOn hf
  have ha := (stokesVector S).continuous.comp_continuousOn hu
  have hb := ((convectionVector S).continuous.comp_continuousOn hu).clm_apply hu
  simpa only [physicalRhs, ContinuousLinearMap.map_sub (project S),
    ContinuousLinearMap.map_smul (project S), stokesVector_apply, convectionVector_apply,
    Function.comp_def, Pi.smul_def] using (hp.fun_sub (ha.const_smul ν)).fun_sub hb

/-- The actual finite ODE supplies continuity of the full physical RHS in
every Hm, as required to pass its integral equation to a smooth limit. -/
theorem continuousOn_physicalRhs (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) {u : ℝ → Space S} {a b : ℝ}
    (hf : ContinuousOn (fun q => (realize 0 (f q)).val) (Icc a b))
    (heq : ∀ t ∈ Icc a b, HasDerivWithinAt u
      (physicalRhs S ν (fun q => (realize 0 (f q)).val) t (u t)) (Icc a b) t) :
    ContinuousOn (fun t => PhysicalControlReachability.rhs m ν (field S (u t))
      (f t + residual S (u t) (f t))) (Icc a b) := by
  have hu : ContinuousOn u (Icc a b) := fun t ht => (heq t ht).continuousWithinAt
  have hr := (realizeMap S m).continuous.comp_continuousOn
    (continuousOn_finiteRhs S ν u (fun q => (realize 0 (f q)).val) hu hf)
  change ContinuousOn (fun t => realizeMap S m
    (physicalRhs S ν (fun q => (realize 0 (f q)).val) t (u t))) (Icc a b) at hr
  simpa only [realizeMap_apply, realize_physicalRhs] using hr

/-- For the true box Galerkin ODE, uniform H3 velocity and H1 force bounds
discharge the residual-Cauchy premise entirely. -/
theorem uniform_cauchy {ν T U F : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (u : ∀ N, ℝ → Space (SobolevFourierTail.box N)) (f : ℝ → SmoothField)
    (heq : ∀ N t, t ∈ Icc 0 T → HasDerivWithinAt (u N)
      (physicalRhs (SobolevFourierTail.box N) ν (fun q => (realize 0 (f q)).val) t (u N t))
      (Icc 0 T) t)
    (hH3 : ∀ N t, t ∈ Icc 0 T → ‖realize 3 (field (SobolevFourierTail.box N) (u N t))‖ ≤ U)
    (hforce : ∀ t, t ∈ Icc 0 T → ‖realize 1 (f t)‖ ≤ F)
    (hinit : CauchySeq (fun N => (u N 0).val)) :
    UniformCauchySeqOn (fun N t => (u N t).val) atTop (Icc 0 T) :=
  FourierGalerkinCauchy.uniform_cauchy_of_residual_tendsto_zero hν hT hU
    SobolevFourierTail.box u f heq (fun N t ht => hH3 N t ⟨ht.1.le, ht.2.le⟩) hinit
    (residual_underlying_tendstoUniformlyOn u f hH3 hforce)

end FlowAnalysis.FourierGalerkinResidualBounds
