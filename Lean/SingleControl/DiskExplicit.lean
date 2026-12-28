module
public import SingleControl.DiskTorus
public import SingleControl.InteriorFormula

/-! # Applying the criterion to the stated cutoffs at b = a/10 -/
@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts Metric TwoDisk
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000
variable {Ω Γ O B : Set Plane} {m n y d q α β w : ℂ} {b R L κ η ρ r : ℝ}
  {A M C v : Plane → Plane} {E : Submodule ℝ (Plane → Plane)}

open Dependency WallEvolution
open ControlFoundations.RadialCutoffs (rho_eq_zero χ_zero)
variable {a : ℝ} {z : Plane}

private theorem with_closed_support (ha : 0 < a)
    (g : Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1
      A M (seed a))
    (hm : ∀ x, (a/10)^2 ≤ Profile.sq (x-Profile.c a) → M x = 0) :
    ClosedArrangement (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1
      A M (seed a) := by
  obtain ⟨hR,hb,_,h,_,hd,hh⟩ := three_vortex_geometry ha le_rfl (by linarith : a/10 ≤ a/8)
  refine ⟨⟨hR,hb,h,hd,hh⟩,?_,g.outer,{g.middle with inside := ?_},
    g.small.mono (subdisk_same (by positivity) (by linarith)),
    g.first,g.second,g.third,g.rigid,g.rigidM,g.rate,g.rateM,g.nonzero⟩
  · rw [map_zero]
    exact closure_disk_small (by positivity) (by linarith)
  · apply closure_minimal
    · intro x hx
      exact le_of_not_gt (fun h' => hx (hm x h'.le))
    · apply isClosed_le _ continuous_const
      unfold Profile.sq
      fun_prop

theorem physical (ha : 0 < a) :
    ClosedArrangement (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1
      (outer a) (middle a) (seed a) := by
  apply with_closed_support ha (physical_setup ha)
  intro x hx
  have he : Profile.coreCut (a/20) (a/10) (Profile.sq (x-Profile.c a)) = 0 := by
    apply χ_zero
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ a/10)] using Real.sqrt_le_sqrt hx
  simp [Dependency.middle,Profile.atCentre,Profile.spin,← sub_eq_add_neg,he]

theorem periodic (ha : 0 < a) :
    ClosedArrangement (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1
      (cellOuter a) (cellMiddle a) (seed a) := by
  apply with_closed_support ha (cell_setup ha)
  intro x hx
  have he := rho_eq_zero false (s := a/50) (q := Profile.sq (x-Profile.c a)) (by linarith)
  simp [cellMiddle,Profile.atCentre,Profile.spin,← sub_eq_add_neg,he]

/-- The bounded weighted profile via the quarter-radius criterion. -/
theorem explicit_wall (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] SingleControl.Interior.weighted a z s₁ s₂ s₃ ∧
      LocallySaturating dom {w} ∧ SingleControl.Interior.Controls Ω (val Ω w) :=
  shifted_wall dom ((physical ha).scale hs) hi

open Planar.TorusCriterion ControlFoundations
open PhysicalObservations (representativeField)

theorem explicit_torus (ha : 0 < a) (ho : Flat (disk z (3*a)))
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    ∃ hu : Supported (disk z (3*a))
        (moveChart z (s₁ • cellOuter a+s₂ • cellMiddle a+s₃ • seed a)),
      Planar.FourierControl.LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
      SingleControl.Periodic.Controls (representativeField (wrap hu)) := by
  have h := (periodic ha).scale hs
  have hu := move_inside h.whole z
  rw [add_zero] at hu
  exact ⟨hu,shifted_torus ho h hu⟩

/-- Theorem 2.1 via the open-orbit criterion, applied to the literal formula. -/
theorem theorem_2_1 (d : SingleControl.Interior.SmoothDomain Ω) (ha : 0 < a)
    (hi : disk z (3*a) ⊆ Ω) :
    SingleControl.Interior.Controls Ω (SingleControl.Interior.field Ω ha z) := by
  obtain ⟨w,he,_,h⟩ := explicit_wall d.wall ha hi (by norm_num : (1:ℝ)*1*1 ≠ 0)
  rw [SingleControl.Interior.unit_weights,← SingleControl.Interior.formula_eq ha] at he
  have hf : SingleControl.Interior.field Ω ha z = val Ω w := by
    apply Lp.ext
    unfold SingleControl.Interior.field ofTest
    exact MemLp.coeFn_toLp _ |>.trans he.symm
  rwa [hf]

open Registry (period period_pos)
open ActuatorFormula (radius)

/-- Theorem 2.3 via the same criterion, including the physical rescaling. -/
theorem theorem_2_3 (ha : 0 < a)
    (hi : InjOn Registry.toTorus {x : Plane | radius (x-z) ≤ 3*a}) :
    SingleControl.Periodic.Controls (ScalarForcing.field (period⁻¹ • z) (div_pos ha period_pos)) := by
  let a' := a/period
  let z' := period⁻¹ • z
  have ha' : 0 < a' := div_pos ha period_pos
  obtain ⟨hu,_,h⟩ := explicit_torus ha' (SingleControl.Periodic.flat_of_chart ha hi)
    (by norm_num : (1:ℝ)*1*1 ≠ 0)
  simp only [one_smul] at hu h
  have he : wrap hu = ScalarForcing.repeated z' ha' 0 := Subtype.ext (repeated_cell z' ha').symm
  rwa [he] at h

end SingleControl.Disk
