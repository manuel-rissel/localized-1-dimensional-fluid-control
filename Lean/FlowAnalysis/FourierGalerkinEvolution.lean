module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinForms
public import FlowAnalysis.FiniteGalerkinODE

@[expose] public section

/-!
# Actual forced Fourier-Galerkin Navier--Stokes evolution

The physical forms instantiate the proved variational ODE construction.
Consequently every finite Fourier subspace has a genuine solution on every
prescribed finite interval for arbitrary continuous L2 forcing and nonnegative
viscosity. Its differential equation uses the physical Navier--Stokes operators;
the energy estimate is independent of the truncation, including the mean mode.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinEvolution

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms PhysicalDriftLipschitz FiniteGalerkinODE
open VariationalGalerkinProblem

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

def system (S : Finset Frequency) (ν : ℝ) (hν : 0 ≤ ν) : VariationalGalerkinSystem (Space S) where
  diffusion := diffusion S ν
  convection := convectionForm S
  convectionBound := convectionBound S
  convectionBound_nonneg := convectionBound_nonneg S
  convection_norm_le := convectionForm_norm_le S
  diffusion_nonneg := diffusion_nonneg S hν
  convection_skew := convectionForm_skew S

def problem (S : Finset Frequency) (ν : ℝ) (hν : 0 ≤ ν)
    (f : ℝ → TorusL2) (u₀ : Space S) : VariationalGalerkinProblem (Space S) where
  system := system S ν hν
  forcing t := force S (f t)
  initial := u₀

/-- The projected physical differential equation in the actual finite space. -/
def physicalRhs (S : Finset Frequency) (ν : ℝ) (f : ℝ → TorusL2)
    (t : ℝ) (u : Space S) : Space S :=
  project S (f t - ν • (stokes 0 (field S u)).val -
    (convection 0 (field S u) (field S u)).val)

theorem problem_rhs (S : Finset Frequency) (ν : ℝ) (hν : 0 ≤ ν)
    (f : ℝ → TorusL2) (u₀ u : Space S) (t : ℝ) :
    (problem S ν hν f u₀).rhs t u = physicalRhs S ν f t u := by
  apply ext_inner_right ℝ
  intro v
  rw [VariationalGalerkinProblem.inner_rhs]
  change -diffusion S ν u v - convectionForm S u u v + force S (f t) v = _
  rw [diffusion_apply, convectionForm_apply, force_apply]
  unfold physicalRhs
  rw [inner_project, inner_sub_left, inner_sub_left, real_inner_smul_left]
  rw [real_inner_eq_complex_re, real_inner_eq_complex_re, real_inner_eq_complex_re]
  ring

/-- Actual existence on arbitrary finite intervals, with no PDE existence
assumption and no constraint on the spatial mean of the initial state or force. -/
theorem exists_solution (S : Finset Frequency) (ν : ℝ) (hν : 0 ≤ ν)
    (f : ℝ → TorusL2) (hf : Continuous f) (u₀ : Space S)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℝ → Space S, u a = u₀ ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t := by
  obtain ⟨u⟩ := (problem S ν hν f u₀).exists_solutionOn hab ((force S).continuous.comp hf)
  refine ⟨u.toFun, u.initial, fun t ht => ?_⟩
  rw [← problem_rhs S ν hν f u₀]
  exact u.hasDerivWithinAt t ht

/-- The finite-space solution is a genuine smooth periodic physical field
at every spatial order, with the corresponding strong Sobolev derivative. -/
theorem physical_derivative (S : Finset Frequency) (ν : ℝ) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b t : ℝ}
    (hu : HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) (m : ℕ) :
    HasDerivWithinAt (fun q => realize m (field S (u q)))
      (realize m (field S (physicalRhs S ν f t (u t)))) (Icc a b) t := by
  exact (realizeMap S m).hasFDerivAt.comp_hasDerivWithinAt t hu

/-- This a priori L2 bound has no Galerkin dimension in its constant. -/
theorem exists_solution_with_energy_bound (S : Finset Frequency) (ν : ℝ) (hν : 0 ≤ ν)
    (f : ℝ → TorusL2) (hf : Continuous f) (u₀ : Space S)
    {a b : ℝ} (hab : a ≤ b) (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    ∃ u : ℝ → Space S, u a = u₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ (‖u₀‖ ^ 2 + M ^ 2) * Real.exp (t - a) := by
  obtain ⟨u⟩ := (problem S ν hν f u₀).exists_solutionOn hab ((force S).continuous.comp hf)
  refine ⟨u.toFun, u.initial, ?_, ?_⟩
  · intro t ht
    rw [← problem_rhs S ν hν f u₀]
    exact u.hasDerivWithinAt t ht
  · exact u.norm_sq_le_forcing_bound hab M (fun t ht => (force_norm_le S (f t)).trans (hM t ht))

end FlowAnalysis.FourierGalerkinEvolution
