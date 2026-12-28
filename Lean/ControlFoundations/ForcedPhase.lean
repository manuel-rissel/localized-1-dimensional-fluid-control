module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference
public import FlowAnalysis.SmoothForcedEvolution

@[expose] public section

/-! # The closed solenoidal phase space for forced evolution -/

noncomputable section

namespace ControlFoundations.ForcedEvolution

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalPhaseSpace
open CanonicalLinearizedProjection (Family)

attribute [local irreducible] TorusSobolev.HasOrder

def phase (m : ℕ) : Submodule ℝ (Sobolev (m : ℝ)) :=
  (smoothStates m).topologicalClosure

def ForceCauchy (m : ℕ) (T : ℝ) (F : ℕ → Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    (∫ t in Icc (0 : ℝ) T, ‖realize (m-1) (field (F n) t) -
      realize (m-1) (field (F k) t)‖ ^ 2) < ε

end ControlFoundations.ForcedEvolution
