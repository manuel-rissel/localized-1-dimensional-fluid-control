module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinEvolution
public import FlowAnalysis.FourierGalerkinProjection
public import FlowAnalysis.EnstrophyEvolution

@[expose] public section

/-!
# Uniform enstrophy bounds for the genuine Fourier--Galerkin solutions

The actual negative Laplacian preserves the finite Fourier space. It is
therefore a legitimate test vector in the coefficient equation. Physical
two-dimensional cancellation and Hilbert differentiation give the exact
gradient-energy rate, and Young's inequality yields a bound with no
Galerkin dimension in its constant.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinEnstrophy

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open PhysicalDriftLipschitz PhysicalEnergy ViscousProfiles
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

def energy (S : Finset Frequency) (u : Space S) : ℝ := inner ℝ (stokesVector S u) u

theorem energy_eq_gradientEnergy (S : Finset Frequency) (u : Space S) :
    energy S u = EnstrophyEvolution.gradientEnergy (field S u) := by
  rw [energy, stokesVector_apply, inner_project, real_inner_eq_complex_re,
    ← field_underlying S u 0]
  exact viscousSobolev_dissipation 0 (field S u) (smooth _) (periodic _)

theorem energy_nonneg (S : Finset Frequency) (u : Space S) : 0 ≤ energy S u := by
  rw [energy_eq_gradientEnergy]
  exact EnstrophyEvolution.gradientEnergy_nonneg _

theorem stokes_symmetric (S : Finset Frequency) (u v : Space S) :
    inner ℝ (stokesVector S u) v = inner ℝ u (stokesVector S v) := by
  rw [← real_inner_comm u (stokesVector S v), stokesVector_apply, stokesVector_apply,
    inner_project, inner_project, real_inner_eq_complex_re, real_inner_eq_complex_re,
    ← field_underlying S v 0, ← field_underlying S u 0]
  exact RoughWeakTimeIntegral.viscous_pair_symm (field S u) (field S v)

theorem convection_stokes_zero (S : Finset Frequency) (u : Space S) :
    inner ℝ (convectionVector S u u) (stokesVector S u) = 0 := by
  rw [convectionVector_apply, inner_project, real_inner_eq_complex_re, stokesVector_underlying]
  change (inner ℂ (PhysicalQuadratic.selfConvection 0 (field S u) (smooth _) (periodic _)).val
    (viscousSobolev 0 (field S u) (smooth _) (periodic _)).val).re = 0
  rw [NonlinearEnstrophy.selfConvection_stokes_inner_zero 0 (field S u)
    (smooth _) (periodic _) (field_divergence S u), Complex.zero_re]

theorem rhs_stokes_pairing (S : Finset Frequency) (ν : ℝ) (f : ℝ → TorusL2)
    (t : ℝ) (u : Space S) :
    inner ℝ (physicalRhs S ν f t u) (stokesVector S u) =
      inner ℝ (f t) (stokesVector S u).val - ν * ‖stokesVector S u‖ ^ 2 := by
  have hB := convection_stokes_zero S u
  rw [convectionVector_apply, inner_project] at hB
  unfold physicalRhs
  rw [inner_project, inner_sub_left, inner_sub_left, real_inner_smul_left,
    ← stokesVector_underlying, real_inner_self_eq_norm_sq, hB, sub_zero]
  rfl

/-- Derivative of the actual gradient energy along a coefficient solution. -/
theorem energy_hasDerivWithinAt (S : Finset Frequency) (ν : ℝ) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b t : ℝ}
    (hu : HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) :
    HasDerivWithinAt (fun s => energy S (u s))
      (2 * inner ℝ (f t) (stokesVector S (u t)).val - 2 * ν * ‖stokesVector S (u t)‖ ^ 2)
      (Icc a b) t := by
  have hA := (stokesVector S).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hi := hA.inner ℝ hu
  convert hi using 1 <;> try rfl
  change _ = inner ℝ (stokesVector S (u t)) (physicalRhs S ν f t (u t)) +
    inner ℝ (stokesVector S (physicalRhs S ν f t (u t))) (u t)
  rw [stokes_symmetric S (physicalRhs S ν f t (u t)) (u t),
    real_inner_comm (physicalRhs S ν f t (u t)) (stokesVector S (u t)),
    rhs_stokes_pairing]
  ring

theorem energy_rate_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → TorusL2) (t : ℝ) (u : Space S) :
    (2 * inner ℝ (f t) (stokesVector S u).val - 2 * ν * ‖stokesVector S u‖ ^ 2) +
      ν * ‖stokesVector S u‖ ^ 2 ≤ ν⁻¹ * ‖f t‖ ^ 2 := by
  rw [real_inner_eq_complex_re]
  have h := EnstrophyEvolution.forcing_stokes_bound hν (f t) (stokesVector S u).val
  change 2 * (inner ℂ (f t) (stokesVector S u).val).re ≤
    ν * ‖stokesVector S u‖ ^ 2 + ν⁻¹ * ‖f t‖ ^ 2 at h
  linarith

/-- Exact gradient-energy balance on any finite ordered time interval. -/
theorem energy_identity (S : Finset Frequency) (ν : ℝ) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) :
    energy S (u b) + 2 * ν * ∫ t in a..b, ‖stokesVector S (u t)‖ ^ 2 =
      energy S (u a) + 2 * ∫ t in a..b, inner ℝ (f t) (stokesVector S (u t)).val := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hA : ContinuousOn (fun t => stokesVector S (u t)) (Icc a b) :=
    (stokesVector S).continuous.comp_continuousOn hc
  have hAv : ContinuousOn (fun t => (stokesVector S (u t)).val) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hA
  have hD : IntervalIntegrable (fun t => ‖stokesVector S (u t)‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hA.norm.pow 2)
  have hP : IntervalIntegrable (fun t => inner ℝ (f t) (stokesVector S (u t)).val)
      volume a b := ContinuousOn.intervalIntegrable_of_Icc hab (hf.inner hAv)
  have hE : ContinuousOn (fun t => energy S (u t)) (Icc a b) := hA.inner hc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hE
    (fun t ht => (energy_hasDerivWithinAt S ν f (hu t (mem_Icc_of_Ioo ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) ((hP.const_mul 2).sub (hD.const_mul (2 * ν)))
  rw [intervalIntegral.integral_sub (hP.const_mul 2) (hD.const_mul (2 * ν)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  linarith

/-- Uniform enstrophy and integrated Stokes-energy estimate. -/
theorem energy_inequality (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) :
    energy S (u b) + ν * ∫ t in a..b, ‖stokesVector S (u t)‖ ^ 2 ≤
      energy S (u a) + ν⁻¹ * ∫ t in a..b, ‖f t‖ ^ 2 := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hA : ContinuousOn (fun t => stokesVector S (u t)) (Icc a b) :=
    (stokesVector S).continuous.comp_continuousOn hc
  have hAv : ContinuousOn (fun t => (stokesVector S (u t)).val) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hA
  have hD : IntervalIntegrable (fun t => ‖stokesVector S (u t)‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hA.norm.pow 2)
  have hP : IntervalIntegrable (fun t => inner ℝ (f t) (stokesVector S (u t)).val)
      volume a b := ContinuousOn.intervalIntegrable_of_Icc hab (hf.inner hAv)
  have hF : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hf.norm.pow 2)
  have hi : (∫ t in a..b, 2 * inner ℝ (f t) (stokesVector S (u t)).val) ≤
      ∫ t in a..b, ν * ‖stokesVector S (u t)‖ ^ 2 + ν⁻¹ * ‖f t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hab (hP.const_mul 2)
      ((hD.const_mul ν).add (hF.const_mul ν⁻¹))
    intro t _
    have hh := energy_rate_bound S hν f t (u t)
    linarith
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hD.const_mul ν) (hF.const_mul ν⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have he := energy_identity S ν f hab hf hu
  linarith

/-- Actual Galerkin solutions satisfy the enstrophy estimate at every time. -/
theorem exists_solution_with_enstrophy (S : Finset Frequency) (ν : ℝ) (hν : 0 < ν)
    (f : ℝ → TorusL2) (hf : Continuous f) (u₀ : Space S)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℝ → Space S, u a = u₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, energy S (u t) + ν * ∫ s in a..t, ‖stokesVector S (u s)‖ ^ 2 ≤
        energy S u₀ + ν⁻¹ * ∫ s in a..t, ‖f s‖ ^ 2 := by
  obtain ⟨u, hi, hu⟩ := exists_solution S ν hν.le f hf u₀ hab
  refine ⟨u, hi, hu, ?_⟩
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := energy_inequality S hν f ht.1 hf.continuousOn
    (fun s hs => (hu s (hsub hs)).mono hsub)
  simpa only [hi] using h

end FlowAnalysis.FourierGalerkinEnstrophy
