module
public import SingleControl.PulseArcTail

/-! # Pulse convergence in a physical tubular chart -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}

/-- The arclength wall can be fixed once for every train. Its coordinate
map agrees pointwise with the given chart and has exactly its period. -/
theorem pulse_convergence {L : ℝ} {fr : Frame L} (tube : Tube fr A E δ)
    (dom : Domain (interior A) Γ) :
    ∃ (c : Wall dom) (f : Frame c.L) (t : Tube f A E δ) (hc : c.path = f.point),
      c.L = L ∧ f.point = fr.point ∧ f.n = fr.n ∧
      ∀ (T b M d : ℝ) (q : ℝ → ℝ) (κ : ℕ → Type) [∀ n, Fintype (κ n)] (m : ℕ)
        (h : ℕ → ℝ) (p : ∀ n, κ n × Fin m → Slot) (u : Series c T b M d q h p),
        ∀ᶠ k : ℕ in atTop, Result (u.drop k) t hc := by
  obtain ⟨c,hL,hc⟩ := ExtensionBounds.registered tube dom
  subst L
  exact ⟨c,fr,tube,hc,rfl,rfl,rfl,fun _ _ _ _ _ _ _ _ _ _ u => u.convergence tube hc⟩

end SingleControl.PulseRestart.Arc
