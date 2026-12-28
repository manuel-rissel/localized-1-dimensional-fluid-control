module
public import SingleControl.Theorems.TorqueJumps
public import SingleControl.Theorems.IncrementWalls
public import SingleControl.EnergyControl

/-! # Availability of both disk jumps from any locally saturating return space -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

variable {ι J : Type} [Fintype ι] [TopologicalSpace J]
  {w : ι → X Ω}

/-- Pass from a disk condition in any one of the four original spaces
to the closed space of uniform energy increments. -/
theorem kernel_available (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : Saturating dom (range w)) (hl : 0 < l) (L R T : ℝ) :
    (angular dom).ker ≤ translations dom w hl L R T := by
  obtain ⟨k,hk⟩ := hs
  let E := translations dom w hl L R T
  have he : admissible dom (energy Ω) k (range w) E := by
    refine ⟨?_,closed_space _,Bounded.stable dom w hl L R T k⟩
    rintro _ ⟨i,rfl⟩
    exact profile_mem dom hl hw i
  have hc : Local (energy Ω) E := by
    rcases hk with ⟨z,r,hr,hi,h⟩ | ⟨z,r,hr,hi,h⟩
    · refine ⟨z,r,hr,hi,fun u h₁ h₂ h₃ h₄ => ?_⟩
      obtain ⟨v,hv,he'⟩ := h u h₁ h₂ h₃ h₄
      exact ⟨v,Bounded.translated_zero dom hw hl L R T k hv,he'⟩
    · refine ⟨z,r,hr,hi,fun u h₁ h₂ h₃ h₄ => ?_⟩
      obtain ⟨v,hv,he'⟩ := h u h₁ h₂ h₃ h₄
      exact ⟨v,Bounded.translated_one dom hw hl L R T k hv,he'⟩
  exact fun _ hx => lower_zero he hc (fun _ _ _ => hx)

theorem jump_continuity (dom : Domain Ω Γ) (U V : Data Ω)
    (x y : C(J,Solenoidal Ω)) (N : C(J,ℝ)) (hn : ∀ j, 0 < N j) (hh : 0 < h) :
    Continuous (fun j => firstJump dom U V (N j) h (x j) (y j)) ∧
    Continuous (fun j => lastJump dom U V (N j) h (x j) (y j)) := by
  have h₀ := (angular dom).continuous.comp x.continuous
  have h₁ := (angular dom).continuous.comp y.continuous
  have hc := (h₁.sub h₀).div (N.continuous.mul (continuous_const (y := h)))
    (fun j => (mul_pos (hn j) hh).ne')
  simp only [firstJump,lastJump,start,finish,DiskControl.ramp,view_add,view_smul]
  exact ⟨((hc.smul continuous_const).add (h₀.smul continuous_const)).sub x.continuous,
    y.continuous.sub ((hc.smul continuous_const).add (h₁.smul continuous_const))⟩

end SingleControl.Theorems.Torque
