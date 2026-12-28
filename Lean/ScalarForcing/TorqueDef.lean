module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidityScalar
public import FlowAnalysis.GreenLogarithm

/-! # Four vanishing moments and the local Biot–Savart torque -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis KillingRigidity DistributionAffine AdjointScalar
open DistributionRigidity

/-- Local tests of zero mass, first moments and second radial moment. -/
def D4 {D : Set (ℝ × ℝ)} (q : localTests D) : Prop :=
  LocalMoments.Balanced q ∧ moment D q = 0

/-- The bilinear expression whose diagonal is the torque of the
periodic velocity reconstructed from the planar vorticity test. -/
def torque {D : Set (ℝ × ℝ)} (q r : localTests D) : ℝ :=
  ∫ p, (q : SchwartzMap (ℝ × ℝ) ℝ) p *
    GreenLogarithm.dot p ((velocity (per D r) : (ℝ × ℝ) → (ℝ × ℝ)) p)

end ControlFoundations.ScalarForcing
