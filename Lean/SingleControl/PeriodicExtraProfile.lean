module
public import SingleControl.PeriodicExtraArrangement
public import SingleControl.PeriodicExtraFourier

/-! # A fixed actuator in any orthogonal chart on the torus -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ActuatorFormula (radius)
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {e : Frame} {W : C(Torus, Plane)} {z : Plane} {a : ℝ}

/-- Periodic control at the given centre and scale for every orthogonal
choice of chart axes, including orientation-reversing charts. -/
theorem fixed_profile (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a})
    (hw : Formula e W z a) : Physical e W z a ∧ Periodic.Controls W := by
  have hf := physical e ha hi
  rw [hw.unique hf.formula]
  exact ⟨hf,(saturates e (div_pos ha period_pos) (Periodic.flat_of_chart ha hi)).2⟩

theorem rotated_profile (e : Frame) (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a})
    {ω : Set Torus} (hω : Periodic.Disk z (3*a) ⊆ ω) :
    ∃ W : C(Torus, Plane), Formula e W z a ∧ tsupport W ⊆ ω ∧
      Physical e W z a ∧ Periodic.Controls W := by
  have hf := physical e ha hi
  refine ⟨_,hf.formula,hf.support.trans (Subset.trans ?_ hω),fixed_profile ha hi hf.formula⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,(show radius x ≤ 5*a/2 from hx).trans (by linarith),rfl⟩

/-- The centre and radius do not depend on the choice of frame. -/
theorem open_region {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ InjOn toTorus {x : Plane | radius (x-z) ≤ 3*a} ∧
      Periodic.Disk z (3*a) ⊆ ω ∧ ∀ e : Frame, ∃ W : C(Torus, Plane),
        Formula e W z a ∧ tsupport W ⊆ ω ∧ Physical e W z a ∧ Periodic.Controls W := by
  obtain ⟨z,a,ha,hi,hd⟩ := Periodic.exists_disk hω hne
  exact ⟨z,a,ha,hi,hd,fun e => rotated_profile e ha hi hd⟩

end SingleControl.PeriodicExtra
