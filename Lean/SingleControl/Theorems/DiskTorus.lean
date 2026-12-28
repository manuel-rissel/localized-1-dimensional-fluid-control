module
public import SingleControl.Theorems.Fourier
public import SingleControl.Theorems.LocalSpaces
public import SingleControl.PeriodicExtraArrangement

/-! # Two disks in a flat chart and arbitrary nonzero weights -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set FlowAnalysis ControlFoundations
open Planar.FourierControl (LocallySaturating)
open Planar.Dependency Planar.Interior Planar.TorusCriterion
open Planar.Interior.TwoDisk (Supported)
open Planar.Interior.Shifts (disk)
open PhysicalObservations (representativeField)
open SingleControl.Disk (ClosedArrangement)
open SingleControl.PeriodicExtra
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => ℝ × ℝ
variable {O : Set P} {u F M C : P → P} {m n : ℂ} {b R L κ η D a : ℝ} {z : P}

theorem periodic_disk_control {hu : Supported O u}
    (h : LocallySaturating (spanFamily (fun _ : Unit => wrap hu))) :
    ScalarControls (representativeField (wrap hu)) :=
  scalar_controls_iff.mpr (family_controls_of_saturation
    (fun _ => wrap_sol hu) (fun _ => wrap_mean hu) h)

/-- Theorem 5.3 for a periodic chart, with a single amplitude. -/
theorem theorem_5_3_ii (ho : Flat O) (h : ClosedArrangement O m n b R L κ η F M C) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap h.whole)) ∧
    ScalarControls (representativeField (wrap h.whole)) := by
  have hs := (Disk.theorem_5_3_ii ho h).1
  exact ⟨hs,periodic_disk_control hs⟩

theorem remark_5_4_ii (ho : Flat O) (h : ClosedArrangement O m n b R L κ η F M C)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (h.scale hs).whole)) ∧
    ScalarControls (representativeField (wrap (h.scale hs).whole)) :=
  theorem_5_3_ii ho (h.scale hs)

local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ

/-- The whole chart can be translated or transformed by an arbitrary
orthogonal map, including an orientation-reversing isometry. -/
theorem chart_matching (e : Frame) (hD : 0 < D) (ho : Flat (disk z D))
    (h : ClosedArrangement (disk 0 D) m n b R L κ η F M C)
    (hu : Supported (disk z D) (moveChart z (push e (F+M+C)))) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
    ScalarControls (representativeField (wrap hu)) := by
  have hs := (PeriodicExtra.chart_control e hD ho h hu).1
  exact ⟨hs,periodic_disk_control hs⟩

theorem weighted_matching (e : Frame) (ha : 0 < a) (ho : Flat (disk z (3*a)))
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ hu : Supported (disk z (3*a)) (moveChart z
      (push e (s₁ • cellOuter a+s₂ • cellMiddle a+s₃ • seed a))),
      LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
      ScalarControls (representativeField (wrap hu)) := by
  obtain ⟨hu,h,_⟩ := PeriodicExtra.weighted_control e ha ho hs
  exact ⟨hu,h,periodic_disk_control h⟩

end SingleControl.Theorems
