module
public import SingleControl.ClearanceBridgeCyclesMove

/-! # Reversals for arbitrary lists of cleared physical fields -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open SingleControl.Reversal

variable {C : Set Plane} {P : List (Leg dom p Y I)}

theorem canonical_leg (hY : ProfileLift p Y) (g : Leg dom p Y I)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc 0 g.duration, g.path r x ∉ inlet c) :
    Move dom p Y I C (g.back hY g.duration) := by
  let f := motion dom p (g.canonical hY)
  have he : (g.canonical hY).s = g.s := (g.permitted.probe hY g.trace).choose_spec
  have hz : EqOn f.Z (Extension.field g.s.ψ) (closure Ω) := by
    intro x hx
    rw [f.agree _ hx,he]
  refine (subdivide (dom := dom) (p := p) (Y := Y) (I := I) f ?_ hc hi g.pos
    (fun x hx => g.clear hY (hi hx) (hs x hx))).1
  intro D hD hD' r hr hsafe
  refine ⟨local_move (g := f) hY g.permitted g.trace hr hz hD hD' hsafe,?_⟩
  exact SingleControl.Chart.preserve dom (Signed.inlet_closed c).isOpen_compl (Signed.disjoint c)
    (.flow f (Signed.positive_source (g := f) g.trace hz) r hsafe) hD'

theorem canonical_list (hY : ProfileLift p Y) (hk : IsCompact C)
    (hi : C ⊆ closure Ω) (hs : clear C P) :
    Move dom p Y I C (walk dom p (canonical hY P)) := by
  induction P generalizing C with
  | nil => exact identity dom p Y I C
  | cons g P ih =>
    have hm := canonical_leg hY g hk hi hs.1
    have he : EqOn (g.back hY g.duration) (g.path g.duration) C :=
      fun x hx => (g.safe hY (hi hx) (hs.1 x hx) (right_mem_Icc.mpr g.pos)).1
    have hi' : g.back hY g.duration '' C ⊆ closure Ω := by
      rw [image_congr he]
      rintro _ ⟨x,hx,rfl⟩
      exact (g.safe hY (hi hx) (hs.1 x hx) (right_mem_Icc.mpr g.pos)).2.1
    exact hm.comp (ih (hk.image hm.cont) hi' (by rw [image_congr he]; exact hs.2))

end SingleControl.ClearanceBridge.Playback
