module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.CircularReduction
public import ControlFoundations.RotationPlane

/-! # Motion of a single small vortex in the presence of an auxiliary field -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open FlowAnalysis RealSmoothSobolev TorusSobolev CircularReduction
open PhysicalPhaseSpace PhysicalTranslatedInteractions

variable {m : ℕ}

/-- A fixed background accompanies the small vortex throughout the disk
in the chart whose origin is its initial center. -/
def SpareMotion (A : Submodule ℝ (Sobolev (m:ℝ))) {a : ℝ} (ha : 0 < a) : Prop :=
  ∃ P : SmoothField, ∀ z : ℝ × ℝ, ‖RotationPlane.E z‖ < a/100 →
    let Y := P + centeredField (show 0 < a/1000 by positivity) z
    Y ∈ solenoidalFields ∧ LocalInteraction.quadratic m Y = 0 ∧ realize m Y ∈ A

end ControlFoundations.ScalarForcing
