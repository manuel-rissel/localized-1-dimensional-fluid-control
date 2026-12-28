module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothFamilySpace

/-!
# The autonomous rapid relation is independent of the horizon

To transfer an approximation to a different horizon, translate the
test interval to the origin and shrink the admissible radius, if needed.
The underlying physical control still has exactly the same duration.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ν T D : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

theorem change_horizon (hν : 0 < ν) (hT : 0 < T) (D : ℝ) {U V : C(K,smoothStates m)}
    (h : (evolution K hν m g T).Relates U V) :
    (evolution K hν m g D).Relates U V := by
  intro ε hε
  obtain ⟨δ,hδ,hprop⟩ := h ε hε
  refine ⟨min δ T,lt_min hδ hT,?_⟩
  intro a b _ _ hab hlen U' hU'
  obtain ⟨Y,hY,he⟩ := hprop 0 (b-a) le_rfl
    (hlen.le.trans (min_le_right _ _)) (sub_pos.mpr hab)
    (by rw [sub_zero]; exact hlen.trans_le (min_le_left _ _)) U'
    (hU'.trans_le (min_le_left _ _))
  refine ⟨Y,fun p => ?_,he⟩
  simpa only [sub_zero] using hY p

theorem idle_horizon (hν : 0 < ν) (hT : 0 < T)
    (hid : ∀ U, (evolution K hν m g T).Relates U U) (D : ℝ) :
    ∀ U, (evolution K hν m g D).Relates U U :=
  fun U => change_horizon hν hT D (hid U)

theorem ambient_le (hν : 0 < ν) (hT : 0 < T)
    (hid : ∀ U, (evolution K hν m g T).Relates U U)
    (hid' : ∀ U, (evolution K hν m g D).Relates U U) :
    ambient (evolution K hν m g T) hid ≤ ambient (evolution K hν m g D) hid' := by
  apply Submodule.topologicalClosure_minimal _ _ (isClosed_ambient _ _)
  rintro _ ⟨d,hd,rfl⟩
  apply (mem_ambient_iff _ hid' d).mpr
  exact fun U a => change_horizon hν hT D (hd U a)

end ControlFoundations.SmoothFamily
