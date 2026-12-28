module
public import SingleControl.PeriodicExtraCell
public import SingleControl.DiskExplicit

/-! # Rotating the two-disk construction locally in a torus chart -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u A M C : P → P}

open FlowAnalysis ControlFoundations Planar.Dependency Planar.TorusCriterion
open Registry (period period_pos)
open PhysicalObservations (representativeField lift_representativeField)
open ActuatorFormula (radius radius_scale)
variable {a : ℝ}
attribute [local irreducible] TorusSobolev.HasOrder

open SingleControl.Disk (Arrangement ClosedArrangement torus_control)
open Planar.FourierControl (LocallySaturating)

/-- Rigid cores remain rigid even under a reflection, which reverses both
angular velocities. The half-plane and disjointness conditions are unchanged. -/
theorem arrange (e : Frame) (hD : 0 < D)
    (h : Arrangement (disk 0 D) m n b R L κ η A M C) :
    ∃ (k l : ℝ), Arrangement (disk 0 D) (e m) (e n) b R L k l
      (push e A) (push e M) (push e C) := by
  obtain ⟨k,hk,hA⟩ := push_core e h.rigid h.geo.large h.rate
  obtain ⟨l,hl,hM⟩ := push_core e h.rigidM h.geo.radius h.rateM
  rw [map_zero] at hA
  refine ⟨k,l,orthogonal_geometry e h.geo,h.inside,?_,?_,?_,
    push_steady e h.outer.smooth h.first,push_steady e h.middle.smooth h.second,
    push_steady e h.small.smooth h.third,hA,hM,hk,hl,push_ne e h.nonzero⟩
  · simpa only [map_zero] using push_supported e h.outer hD
  · simpa only [axes_center] using push_supported e h.middle h.geo.positive
  · simpa only [axes_center] using push_supported e h.small (by linarith [h.geo.radius])

/-- Apply the local rotation argument before periodization, not to a global
rotation of the lattice. This also covers three arbitrary nonzero weights. -/
theorem chart_control (e : Frame) (hD : 0 < D) (ho : Flat (disk z D))
    (h : ClosedArrangement (disk 0 D) m n b R L κ η A M C)
    (hu : Supported (disk z D) (moveChart z (push e (A+M+C)))) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
    Periodic.Controls (representativeField (wrap hu)) := by
  obtain ⟨_,_,h'⟩ := h.toArrangement
  obtain ⟨_,_,g⟩ := arrange e hD h'
  apply torus_control ho hu (by linarith [h.geo.radius] : 0 < R/4)
    (move_disk (z := z) g.chart Subset.rfl) (move_inside g.small z)
    (move_ne_zero g.nonzero z) (move_steady g.third z)
  intro E hr hw
  rw [push_add,push_add] at hw
  exact g.shifted (z := z) Subset.rfl hr hw

theorem weighted_control (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a)))
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ hu : Supported (disk z (3*a)) (moveChart z
      (push e (s₁ • cellOuter a+s₂ • cellMiddle a+s₃ • seed a))),
      LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
      Periodic.Controls (representativeField (wrap hu)) := by
  have h := (SingleControl.Disk.periodic ha).scale hs
  have hu := move_inside (push_supported e h.whole (by positivity)) z
  rw [map_zero,add_zero] at hu
  exact ⟨hu,chart_control e (by positivity) ho h hu⟩

theorem saturates (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a))) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (chart_support e z ha))) ∧
    Periodic.Controls (field e z ha) :=
  chart_control e (by positivity) ho (SingleControl.Disk.periodic ha) (chart_support e z ha)

end SingleControl.PeriodicExtra
