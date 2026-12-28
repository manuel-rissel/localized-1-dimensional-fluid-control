module
public import SingleControl.PulseArcConvergence
public import SingleControl.ConeFrameTube

/-! # The common pulse estimate on any admissible fluid domain -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal


/-- The domain determines the arclength wall before any control, force,
partition or test is chosen. Along every sufficiently fine tail, the physical
inputs determine a nonempty class of solutions. Under the two cell moments
they converge strongly at the terminal time to one effective endpoint. -/
theorem wall_pulses {Ω Γ : Set Plane} (dom : Domain Ω Γ) :
    ∃ (A E : Set Plane) (δ : ℝ) (d₀ : Domain (interior A) Γ)
      (c : Wall d₀) (f : Frame c.L) (tube : Tube f A E δ) (hc : c.path = f.point),
      interior A = Ω ∧ A = closure Ω ∧
      ∀ (T b M d : ℝ) (q : ℝ → ℝ) (κ : ℕ → Type) [∀ n, Fintype (κ n)] (m : ℕ)
        (h : ℕ → ℝ) (p : ∀ n, κ n × Fin m → Slot) (u : Series c T b M d q h p),
        ∀ᶠ k : ℕ in atTop, PhysicalConclusion (u.drop k) tube hc := by
  obtain ⟨L,fr,A,E,δ,hΩ,hA,t⟩ := tube_exists dom
  subst Ω
  obtain ⟨c,f,tube,hc,_,_,_,hr⟩ := pulse_convergence t dom
  refine ⟨A,E,δ,dom,c,f,tube,hc,rfl,hA,?_⟩
  intro T b M d q κ _ m h p u
  exact (hr T b M d q κ m h p u).mono fun _ he => he.physical

end SingleControl.PulseRestart.Arc
