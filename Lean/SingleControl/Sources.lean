module
public import SingleControl.LocalPowers

/-! # Generation by harmonic streams with localized traces -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Linearised.Wall.Sobolev
open Set SingleControl.Bracket
open scoped ContDiff

/-- The trace of the Hamiltonian vanishes off the chosen wall patch.
The extension outside the closed fluid region is immaterial. -/
def sources (Ω E : Set Plane) : Fields :=
  {Z | ∃ s : Switched.Stream, s.Harmonic Ω ∧
    (∀ x ∈ frontier Ω, x ∉ E → s.ψ x = 0) ∧
    EqOn Z (Extension.field s.ψ) (closure Ω)}

variable {Ω Γ E U : Set Plane} (q : Local Ω E)

theorem Local.source (dom : Domain Ω Γ) (i : ℕ) :
    ∃ g : Extension.Flow (closure Ω) (harmonicPower q.c i), g.Z ∈ sources Ω E := by
  obtain ⟨g⟩ := Extension.exists_extension dom.bounded.closure _ (q.power_smooth i)
  exact ⟨g,q.power i,q.power_harmonic dom i,q.power_zero i,fun x hx => g.agree x hx⟩

theorem Local.family_mem (dom : Domain Ω Γ) (ho : IsOpen U) {A : Fields}
    (hA : sources Ω E ⊆ A) :
    family (U ∩ closure Ω) q.c ⊆ streams A U ho (closure Ω) := by
  rintro _ ⟨i,j,rfl⟩
  let p := harmonicPower q.c i
  let r := harmonicPower q.c j
  obtain ⟨g,hg⟩ := q.source dom i
  obtain ⟨h,hh⟩ := q.source dom j
  have hp : ContDiff ℝ 2 p := (q.power_smooth i).of_le (by simp)
  have hr : ContDiff ℝ 2 r := (q.power_smooth j).of_le (by simp)
  refine ⟨poisson p r,fun _ => rfl,?_,(ApproximatesOn.of_mem (bracket_mem g h ho (hA hg) (hA hh))).congr ?_⟩
  · intro x _
    have a := column_diff (hp.contDiffAt (x := x))
    have b := column_diff (hr.contDiffAt (x := x))
    exact ((a one).mul (b two)).sub ((a two).mul (b one))
  · have hd (k : ℕ) (f : Extension.Flow (closure Ω) (harmonicPower q.c k)) :
        EqOn (fderiv ℝ f.Z) (fderiv ℝ (Extension.field (harmonicPower q.c k))) (closure Ω) :=
      same_derivative (unique_wall dom) (fun x _ => f.smooth.differentiable (by simp) x)
        (fun x _ => (Extension.field_smooth (q.power_smooth k)).differentiable (by simp) x)
        (fun x hx => f.agree x hx)
    intro x hx
    rw [← poisson_field hp.contDiffAt hr.contDiffAt]
    unfold SingleControl.Bracket.commutator
    rw [hd i g hx.2,hd j h hx.2,g.agree x hx.2,h.agree x hx.2]

theorem Local.approximation (dom : Domain Ω Γ) (ho : IsOpen U) {A : Fields}
    (hA : sources Ω E ⊆ A)
    {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (h0 : ∀ t, f (t,0) = 0) :
    ApproximatesOn A U ho (closure Ω)
      (Extension.field (pull (weight q.c) (coordinate q.c) f)) := by
  apply powers_suffice q.c (fun x _ => q.smooth.differentiable (by simp) x)
    (fun x hx => q.cr dom x hx.2) _ (fun _ _ => (q.weight_smooth.of_le (by simp)).contDiffAt)
    (fun _ _ => (q.coord_smooth.of_le (by simp)).contDiffAt) _ (q.family_mem dom ho hA) hf h0
  · rw [inter_comm]; exact (unique_wall dom).inter ho
  · intro x hx
    have hi : Ω ⊆ {x | 0 ≤ (q.c x).im} := fun y hy => (q.positive y hy).le
    exact closure_minimal hi (isClosed_le continuous_const
      (Complex.continuous_im.comp q.smooth.continuous)) hx.2

end SingleControl.Chart
