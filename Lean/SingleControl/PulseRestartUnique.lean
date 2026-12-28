module
public import SingleControl.ImpulseGeneralLimit
public import SingleControl.ConeStreamTests
public import SingleControl.ConeSolve

/-! # A common terminal value for the effective equation -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.ImpulseGeneral
open scoped Topology

variable {Ω Γ : Set Plane} {K T R : ℝ} {l : VelocityInterpolation Ω K}
  {x : H Ω} {F : Load Ω T} {Y : ℝ → H Ω}
  {H₁ H₂ : ℝ → Scalar Ω →L[ℝ] H Ω}
  {D₁ D₂ : V Ω T →L[ℝ] Load Ω T}
  {U : ℝ → H Ω} {w : V Ω T} {z : X Ω} {y : ℕ → H Ω}

/-- A choice of spatial multiplier or of the effective solution does not
affect the graph-norm limit. -/
theorem same_terminal (d : Domain Ω Γ) (ht : 0 ≤ T)
    (hR : 0 ≤ R) (hY : Velocity T R Y)
    (h₁ : Multiplies T Y H₁) (t₁ : Transported D₁ H₁)
    (h₂ : Multiplies T Y H₂) (t₂ : Transported D₂ H₂)
    (hw : Path l 1 x w (F + D₁ w) U) (hz : val Ω z = U T)
    (hy : Convergence l x F D₂ y) :
    (∀ᶠ n in atTop, val Ω (strongValue Ω (y n)) = y n) ∧
      Tendsto (fun n => strongValue Ω (y n)) atTop (𝓝 z) := by
  rw [← t₁.unique t₂ h₁ h₂] at hy
  obtain ⟨w',U',z',hw',hz',h,hl⟩ := hy
  have he := (Cone.Rough.unique hw hw' d one_pos (t₁.bounded h₁ hY hR)).1
  have hh : z = z' := val_injective d.isOpen
    (hz.trans ((he (show T ∈ Icc (0:ℝ) T from ⟨ht,le_rfl⟩)).trans hz'.symm))
  exact ⟨h,hh.symm ▸ hl⟩

end SingleControl.PulseRestart
