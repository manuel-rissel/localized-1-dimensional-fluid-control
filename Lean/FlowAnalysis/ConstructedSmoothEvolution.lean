module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GalerkinSmoothExistence
public import FlowAnalysis.SmoothEvolutionGluing

@[expose] public section

/-!
# Constructed standard smooth Navier--Stokes evolutions

For every positive viscosity, genuine Fourier--Galerkin solutions, uniform
all-order estimates, and strong Sobolev limits prove finite-horizon smooth
existence. Uniqueness glues those solutions globally, with the genuine
initial-time derivative supplied by the proved linear extension. Thus the
existing smooth-force, constant-force, and free-evolution interfaces are
inhabited here with no further evolution or existence hypothesis.
-/

noncomputable section

namespace FlowAnalysis.ConstructedSmoothEvolution

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open CanonicalLinearizedProjection PhysicalForcedReference

abbrev Plane := ℝ × ℝ

/-- Jointly smooth periodic prescribed forcing supplies all time-continuous
Sobolev realizations required by the actual Galerkin limit construction. -/
theorem finite_exists {ν : ℝ} (hν : 0 < ν) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (F : Family) (T : ℝ) (hT : 0 < T) :
    ∃ u : ℝ → SmoothField, u 0 = v ∧
      (∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0) ∧
      ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (u s))
        (PhysicalControlReachability.rhs m ν (u t) (PhysicalForcedReference.field F t))
        (Icc 0 T) t :=
  GalerkinSmoothExistence.exists_smooth_solution hν hT (PhysicalForcedReference.field F)
    (fun m => (PhysicalForcedReference.field_contDiff F m).continuous) v hv

/-- Actual global smooth evolution with prescribed jointly smooth periodic
forcing, constructed for every positive viscosity. -/
def smoothForce (ν : ℝ) (hν : 0 < ν) : SmoothForcedEvolution.Data ν :=
  SmoothEvolutionGluing.dataOfFinite hν.le (finite_exists hν)

/-- Actual global evolution under an arbitrary fixed smooth physical force.
The spatial mean is retained, and the chosen negative-time extension is
solenoidal and has the correct derivative at zero. -/
def constantForce (ν : ℝ) (hν : 0 < ν) : DirectPhysicalAvailability.ConstantForceData ν :=
  SmoothEvolutionGluing.constantDataOfFinite hν.le (finite_exists hν)

/-- The constructed zero-force specialization gives the standard smooth
free evolution, without a separate well-posedness assumption. -/
def freeData (ν : ℝ) (hν : 0 < ν) : SmoothFreeEvolution.Data ν :=
  (constantForce ν hν).toFreeData

theorem smoothForce_nonempty {ν : ℝ} (hν : 0 < ν) : Nonempty (SmoothForcedEvolution.Data ν) :=
  ⟨smoothForce ν hν⟩

theorem constantForce_nonempty {ν : ℝ} (hν : 0 < ν) :
    Nonempty (DirectPhysicalAvailability.ConstantForceData ν) := ⟨constantForce ν hν⟩

theorem freeData_nonempty {ν : ℝ} (hν : 0 < ν) : Nonempty (SmoothFreeEvolution.Data ν) :=
  ⟨freeData ν hν⟩

end FlowAnalysis.ConstructedSmoothEvolution
