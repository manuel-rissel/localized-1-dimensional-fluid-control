module

public import SingleControl.PulseFixedRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting one uniform auxiliary constant from a family of grids
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C : ℝ}

variable {A : Set Plane} {Δ : ℝ}


theorem FixedMesh.uniform (dom : Domain (interior A) Γ) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hβ : 0 ≤ β) (hc : 0 ≤ C) (Δ M X : ℝ) (l : VelocityInterpolation (interior A) K)
    {B : V (interior A) T →L[ℝ] Load (interior A) T} (hb : Bounded B M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (p : ι → Slot) (Z : ℝ → (Scalar (interior A)))
        (F : Load (interior A) T) (u : V (interior A) T) (q : FixedMesh dom T Δ γ h β C p Z l (F+B u) u),
      ‖recover dom (Z 0)‖ ≤ X → ‖F‖ ≤ X →
      (∀ t ∈ Icc 0 T, ‖recover dom (Z t)‖ ≤ D) ∧ ‖(curl (interior A)).compLpL 2 (time T) u‖ ≤ D ∧
      ∃ a : Auxiliary dom T Δ h D p Z, a.Equation l (recover dom (Z 0)) u (F+B u) ∧
        a.W = q.W ∧ a.old = q.old ∧ a.moved = q.moved ∧ a.incoming = q.incoming ∧
        a.P = q.P ∧ a.Y = q.Y ∧ a.S = q.S := by
  have hkin := Kinetic.uniform dom hT hγ hβ hc M X
  let L := hkin.choose
  have hl := hkin.choose_spec.2
  have hrough := rough_bound B
  let R := hrough.choose
  have hR := hrough.choose_spec.1
  have hr' := hrough.choose_spec.2
  let D := max C (max (T/γ) (max (β*(T/γ+L)) (max (√L) (ceiling dom T K (√L) X R))))
  have hd : C ≤ D := le_max_left _ _
  have hg : T/γ ≤ D := le_max_of_le_right (le_max_left _ _)
  have hs : β*(T/γ+L) ≤ D := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hv : √L ≤ D :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have he : ceiling dom T K (√L) X R ≤ D :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have ht : Tendsto (fun h => D*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul D).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨D,hc.trans hd,?_⟩
  filter_upwards [hl,ht.eventually (gt_mem_nhds zero_lt_one)] with h hh hh'
  intro ι _ p Z F u q hx hf
  have hg' := hh ι p q.S K l B F u q.slotFlux _ q.increment q.kinetic hb hx hf
  have hu := hg'.1
  have hw := hg'.2.1
  have ha := hg'.2.2
  have hr := (rate_ceiling dom K B hR hr' hf hw).trans he
  have hw' := q.to_weights ha hs hd hT hg
  exact ⟨fun t ht => (hu t ht).trans hv,hw.trans hv,q.toAuxiliary hT hd hh'.le hw' hu hr,
    q.equation_aux hT hd hh'.le hw' hu hr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SingleControl.Pulse.Cartesian
