module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ConstructedSmoothEvolution
public import FlowAnalysis.CanonicalFreeEndpoint
public import FlowAnalysis.MainTheoremInterfaces

@[expose] public section

/-!
# Construction of every standard evolution input of the main theorem

Positive viscosity is the sole premise. The smooth forced evolutions are
constructed from actual Fourier--Galerkin solutions and Sobolev limits;
the rough free curve is their canonical Fourier-approximation limit. Its
endpoint map has the proved compatibility, fixed-time continuity and
joint initial-time continuity required by the control theorem.

Thus `MainTheoremInterfaces.StandardEvolution` is inhabited here, rather
than retained as an unproved well-posedness hypothesis.
-/

noncomputable section

namespace FlowAnalysis.ConstructedStandardEvolution

open MainTheoremInterfaces RealOrderPhysicalTrajectories

/-- All standard Navier--Stokes evolution obligations used by the main
theorem, with no evolution, compactness or regularity input premise. -/
def standardEvolution (ν : ℝ) (hν : 0 < ν) : StandardEvolution ν where
  constantForce := ConstructedSmoothEvolution.constantForce ν hν
  smoothForce := ConstructedSmoothEvolution.smoothForce ν hν
  endpoint := CanonicalFreeEndpoint.endpoint hν
    (ConstructedSmoothEvolution.freeData ν hν) (controlOrder 0)
  compatible := CanonicalFreeEndpoint.endpoint_compatible hν
    (ConstructedSmoothEvolution.freeData ν hν) (controlOrder 0)
  endpoint_continuous := CanonicalFreeEndpoint.endpoint_continuous hν
    (ConstructedSmoothEvolution.freeData ν hν) (controlOrder 0)
  endpoint_joint_zero := CanonicalFreeEndpoint.endpoint_joint_zero hν
    (ConstructedSmoothEvolution.freeData ν hν) (controlOrder 0)
    (by simpa only [main_control_order] using (le_refl (4 : ℕ)))
  regularizingFree := RegularizingFreeExistence.curve hν
    (ConstructedSmoothEvolution.freeData ν hν)

theorem standardEvolution_nonempty {ν : ℝ} (hν : 0 < ν) : Nonempty (StandardEvolution ν) :=
  ⟨standardEvolution ν hν⟩

end FlowAnalysis.ConstructedStandardEvolution
