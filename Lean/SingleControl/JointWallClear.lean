module
public import SingleControl.JointWallSimultaneous
public import SingleControl.ConeHeatRealization
public import SingleControl.InletClearance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inlet cone and geometric clearance in the final control reduction -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


open SingleControl.Reversal

theorem off_inlet (dom : Domain Ω Γ) (c : Arcs Ω Γ) : Ω ⊆ (inlet c)ᶜ :=
  fun _ hx hu => (inlet_on_wall dom c hu).2 (dom.isOpen.interior_eq.symm ▸ hx)

/-- The cone realization, clearance including the inlet endpoints,
and the negative final cut are supplied by the physical constructions. -/
theorem Words.clear {u : Cut.OutwardLift m Y} {E : Set Plane}
    {hu : IsOpen (inlet c)ᶜ} {hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E)}
    (h : Words dom u φ E (inlet c)ᶜ hu hd)
    (ho : IsOpen E) (hne : (frontier Ω ∩ E).Nonempty)
    (hs : Cut.Clears u) (hcut : Cut.realizes u dom)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hn : ∃ y, φ y ≠ 0) :
    Elementary dom c Y φ := by
  refine h.elementary ho hne (off_inlet dom c) hs ?_ hcut hY hφ
  intro T η ε
  exact Cone.Passive.realization dom hY hφ hn

/-- The two uses of local availability are the injection and the
intermediate harmonic words. The final cut uses the inlet cone directly. -/
theorem LocalTraces.of_words (h : LocalTraces dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hn : ∃ y, φ y ≠ 0)
    (hw : ∀ u : Cut.OutwardLift m Y, Cut.Clears u → ∃ E : Set Plane,
      IsOpen E ∧ (frontier Ω ∩ E).Nonempty ∧
      ∃ hu : IsOpen (inlet c)ᶜ, ∃ hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E),
        Words dom u φ E (inlet c)ᶜ hu hd) : TestControl dom m φ := by
  obtain ⟨u,hcut,hs⟩ := Cut.clearing_cut dom hY
  obtain ⟨E,ho,hne,hu,hd,hword⟩ := hw u hs
  exact h.testControl (hword.clear ho hne hs hcut hY hφ hn) hY hφ hn

end SingleControl.JointWall
