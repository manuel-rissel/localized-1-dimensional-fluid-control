module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinDerivatives

@[expose] public section

/-!
# The actual Fourier Galerkin equation with its physical residual force

The finite Fourier ODE is the full smooth Navier--Stokes equation with one
additional real solenoidal physical force. This force is exactly the Fourier
tail of the projected transport minus projected forcing. In particular its
definition does not retain a nonvanishing gradient part of the forcing.

All identities hold at every integer Sobolev order. The final derivative
theorems apply to the genuine finite-dimensional ODE, rather than assuming a
second equation for the physical representative.
-/

noncomputable section

set_option maxHeartbeats 100000

namespace FlowAnalysis.FourierGalerkinResidual

open Set FourierLeray TorusFourier TorusSobolev TorusReal
open RealSmoothSobolev RealSobolevDensity FourierGalerkinSpace FourierGalerkinForms
open FourierGalerkinProjection FourierGalerkinEvolution FourierGalerkinDerivatives
open PhysicalDriftLipschitz PhysicalTranslatedControl PhysicalSobolevLowering
open PhysicalPressureRecovery

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

private theorem projected_add (u v : SmoothField) :
    projectedField (u + v) = projectedField u + projectedField v := by
  apply realize_injective 0
  simp only [realize_projectedField, map_add]

private theorem projected_sub (u v : SmoothField) :
    projectedField (u - v) = projectedField u - projectedField v := by
  apply realize_injective 0
  simp only [realize_projectedField, map_sub]

/-- The true smooth solenoidal part of transport minus the physical force. -/
def defect (u f : SmoothField) : SmoothField :=
  projectedField (transportField u u - f)

theorem defect_expand (u f : SmoothField) :
    defect u f = projectedField (transportField u u) - projectedField f :=
  projected_sub _ _

theorem realize_defect (m : ℕ) (u f : SmoothField) :
    realize m (defect u f) =
      PhysicalDriftLipschitz.convection m u u - projection (m : ℝ) (realize m f) := by
  simp only [defect, realize_projectedField, map_sub]
  rfl

theorem defect_leray_fixed (u f : SmoothField) :
    leray (realize 0 (defect u f)).val = (realize 0 (defect u f)).val := by
  simp only [defect, realize_projectedField, projection_underlying, leray_idempotent]

/-- The actual smooth physical force omitted by the finite Fourier equation. -/
def residual (S : Finset Frequency) (u : Space S) (f : SmoothField) : SmoothField :=
  defect (field S u) f - field S (project S (realize 0 (defect (field S u) f)).val)

theorem realize_residual (S : Finset Frequency) (m : ℕ) (u : Space S) (f : SmoothField) :
    realize m (residual S u f) = realize m (defect (field S u) f) -
      truncate (m : ℝ) (symmetricSet S) (realize m (defect (field S u) f)).val := by
  rw [residual, map_sub, realize_project S m _ (RealSobolevReality.realize_isReal 0 _)
    (defect_leray_fixed _ _)]
  simp only [realize_underlying]

theorem residual_leray_fixed (S : Finset Frequency) (u : Space S) (f : SmoothField) :
    leray (realize 0 (residual S u f)).val = (realize 0 (residual S u f)).val := by
  rw [residual, map_sub]
  change leray ((realize 0 (defect (field S u) f)).val -
    (realize 0 (field S (project S (realize 0 (defect (field S u) f)).val))).val) =
      (realize 0 (defect (field S u) f)).val -
        (realize 0 (field S (project S (realize 0 (defect (field S u) f)).val))).val
  rw [map_sub, defect_leray_fixed, field_underlying, leray_fixed]

theorem residual_divergence (S : Finset Frequency) (u : Space S) (f : SmoothField) :
    ∀ p, PhysicalStress.divergence (residual S u f : (ℝ × ℝ) → (ℝ × ℝ)) p = 0 := by
  apply PhysicalPhaseSpace.divergence_zero_of_projection_realize 0
  exact Subtype.ext (residual_leray_fixed S u f)

theorem projected_residual (S : Finset Frequency) (u : Space S) (f : SmoothField) :
    projectedField (residual S u f) = residual S u f := by
  apply realize_injective 0
  rw [realize_projectedField]
  exact Subtype.ext (residual_leray_fixed S u f)

theorem physicalRhs_decomposition (S : Finset Frequency) (ν : ℝ)
    (f : ℝ → SmoothField) (u : Space S) (t : ℝ) :
    physicalRhs S ν (fun q => (realize 0 (f q)).val) t u =
      -(ν • stokesVector S u) - project S (realize 0 (defect (field S u) (f t))).val := by
  have hz : (realize 0 (defect (field S u) (f t))).val =
      (PhysicalDriftLipschitz.convection 0 (field S u) (field S u)).val -
        leray (realize 0 (f t)).val := by
    exact congrArg Subtype.val (realize_defect 0 (field S u) (f t))
  rw [hz]
  simp only [physicalRhs, map_sub, map_smul, project_leray, stokesVector_apply]
  abel

theorem rhsField_residual (S : Finset Frequency) (ν : ℝ) (u : Space S) (f : SmoothField) :
    rhsField ν (field S u) (f + residual S u f) =
      -(ν • laplacianField (field S u)) -
        field S (project S (realize 0 (defect (field S u) f)).val) := by
  rw [rhsField, projected_add, projected_residual]
  unfold residual
  rw [defect_expand]
  abel

private theorem stokes_sub (S : Finset Frequency) (ν : ℝ) (u : Space S) (v : SmoothField) :
    -(ν • field S (stokesVector S u)) - v = -(ν • laplacianField (field S u)) - v := by
  rw [field_stokesVector S u]

theorem field_physicalRhs (S : Finset Frequency) (ν : ℝ)
    (f : ℝ → SmoothField) (u : Space S) (t : ℝ) :
    field S (physicalRhs S ν (fun q => (realize 0 (f q)).val) t u) =
      rhsField ν (field S u) (f t + residual S u (f t)) := by
  rw [physicalRhs_decomposition, rhsField_residual]
  change fieldLinear S (-(ν • stokesVector S u) - _) = _
  rw [map_sub, map_neg, map_smul]
  change -(ν • field S (stokesVector S u)) -
    field S (project S (realize 0 (defect (field S u) (f t))).val) = _
  exact stokes_sub S ν u _

/-- Every spatial Sobolev order sees the same full physical residual equation. -/
theorem realize_physicalRhs (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) (u : Space S) (t : ℝ) :
    realize m (field S (physicalRhs S ν (fun q => (realize 0 (f q)).val) t u)) =
      PhysicalControlReachability.rhs m ν (field S u) (f t + residual S u (f t)) := by
  rw [field_physicalRhs, realize_rhsField]

/-- The genuine finite-dimensional ODE supplies the full physical equation
with exactly the residual above, including endpoint derivatives within the interval. -/
theorem hasDerivWithinAt_physical (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) {u : ℝ → Space S} {a b t : ℝ}
    (hu : HasDerivWithinAt u
      (physicalRhs S ν (fun q => (realize 0 (f q)).val) t (u t)) (Icc a b) t) :
    HasDerivWithinAt (fun q => realize m (field S (u q)))
      (PhysicalControlReachability.rhs m ν (field S (u t)) (f t + residual S (u t) (f t)))
      (Icc a b) t := by
  have h := physical_derivative S ν (fun q => (realize 0 (f q)).val) hu m
  rwa [realize_physicalRhs] at h

theorem hasDerivAt_physical (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) {u : ℝ → Space S} {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hu : HasDerivWithinAt u
      (physicalRhs S ν (fun q => (realize 0 (f q)).val) t (u t)) (Icc a b) t) :
    HasDerivAt (fun q => realize m (field S (u q)))
      (PhysicalControlReachability.rhs m ν (field S (u t)) (f t + residual S (u t) (f t))) t :=
  (hasDerivWithinAt_physical S m ν f hu).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem continuousOn_physical (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) {u : ℝ → Space S} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u
      (physicalRhs S ν (fun q => (realize 0 (f q)).val) t (u t)) (Icc a b) t) :
    ContinuousOn (fun q => realize m (field S (u q))) (Icc a b) :=
  fun t ht => (hasDerivWithinAt_physical S m ν f (hu t ht)).continuousWithinAt

end FlowAnalysis.FourierGalerkinResidual
