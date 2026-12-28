module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Chart
public import Planar.FiniteControls.Family
public import Planar.Periodic.Target

/-! # Identifying the scalar control and the physical torus actuator -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set FlowAnalysis ControlFoundations LocalizedBoundary.Spatial
open ControlFoundations.Registry (period period_pos)
open ControlFoundations.PhysicalObservations (lift_representativeField)
open PeriodicVortices (periodizeVector)
open TranslatedInteractions (translate)
open Planar.Interior.Shifts (disk)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1400000

variable {a : ℝ} {x z : Plane}

theorem repeated_cell (z : Plane) (ha : 0 < a) :
    (ScalarForcing.repeated z ha 0).val = periodizeVector 1 (translate z (cell a)) :=
  (cell_periodic ha z).symm

/-- The one-profile theorem uses precisely the physical formula (2.1),
with the same normalization as in the bounded domain. -/
theorem field_raw (ha : 0 < a) (hs : 10*a < 1) (hx : x ∈ disk z (3*a)) :
    Registry.lift (ScalarForcing.field z ha) (period • x) =
      Profile.raw (period*a) (period • z) (period • x) := by
  rw [ScalarForcing.field,lift_representativeField,PeriodGeometry.rescale_apply,
    inv_smul_smul₀ period_pos.ne',repeated_cell z ha]
  exact cell_chart_formula ha hs hx

/-- The single coefficient in a unit-indexed family supplies all orders
of approximation and exact observations of Theorem 2.3 simultaneously. -/
theorem scalar_control {W : C(Registry.Torus, Registry.Plane)}
    (h : FiniteControls.Controls (fun _ : Unit => W)) : Periodic.AllOrders W := by
  intro ν T ε hν hT hε r k hk f hf hr x hx v hv L
  obtain ⟨α,hα,u,hu,hy⟩ := h ν T ε hν hT hε r k hk f hf hr x hx v hv L
  obtain ⟨hc,hd,hs⟩ := hα ()
  have he : FiniteControls.total f (fun _ : Unit => W) α =
      fun t => f t + α () t • Registry.toL2 W := by
    funext t
    simp [FiniteControls.total]
  rw [he] at hu
  exact ⟨α (),hc,hd,hs,u,hu,hy⟩

end Planar.Dependency
