module
public import SingleControl.ClearanceBridgePaths

/-! # Backward trajectories for arbitrary finite lists of physical fields -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open SingleControl.Reversal

/-- The list is read backwards from the last cut. -/
def run : List (Leg dom p Y I) → Plane → Plane
  | [] => id
  | g :: P => run P ∘ g.path g.duration

/-- Clearance is imposed on the entire swept set at every intermediate
time, including the two endpoints of every leg. -/
def clear (C : Set Plane) : List (Leg dom p Y I) → Prop
  | [] => True
  | g :: P => (∀ x ∈ C, ∀ t ∈ Icc 0 g.duration, g.path t x ∉ inlet c) ∧
      clear (g.path g.duration '' C) P

variable {P : List (Leg dom p Y I)} {C : Set Plane}

def canonical (hY : ProfileLift p Y) (P : List (Leg dom p Y I)) :=
  P.map fun g => (g.canonical hY,g.duration)

theorem positive (hY : ProfileLift p Y) (P : List (Leg dom p Y I)) :
    eligible (canonical hY P) := by
  intro z hz
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
  exact g.pos

theorem canonical_clear (hY : ProfileLift p Y) (hi : C ⊆ closure Ω) (hc : clear C P) :
    path_clear dom p C (canonical hY P) ∧ EqOn (walk dom p (canonical hY P)) (run P) C ∧
      MapsTo (run P) C (closure Ω) ∧ MapsTo (run P) (C ∩ Ω) Ω := by
  induction P generalizing C with
  | nil =>
    exact ⟨trivial,fun _ _ => rfl,fun _ hx => hi hx,fun _ hx => hx.2⟩
  | cons g P ih =>
    have hs := hc.1
    have hw (x) (hx : x ∈ C) := g.safe hY (hi hx) (hs x hx) (right_mem_Icc.mpr g.pos)
    have hp : g.path g.duration '' C ⊆ closure Ω := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hw x hx).2.1
    obtain ⟨hP,hg,hz,hm⟩ := ih hp hc.2
    change path_clear dom p C ((g.canonical hY,g.duration) :: canonical hY P) ∧ _
    refine ⟨⟨fun x hx => g.clear hY (hi hx) (hs x hx),?_⟩,?_,?_,?_⟩
    · have he : EqOn ((motion dom p (g.canonical hY)).Φ g.duration) (g.path g.duration) C :=
        fun x hx => (hw x hx).1
      rwa [image_congr he]
    · intro x hx
      change walk dom p (canonical hY P) (g.back hY g.duration x) = run P (g.path g.duration x)
      rw [(hw x hx).1]
      exact hg (mem_image_of_mem _ hx)
    · exact fun _ hx => hz (mem_image_of_mem _ hx)
    exact fun x hx => hm ⟨mem_image_of_mem _ hx.1,(hw x hx.1).2.2 hx.2⟩

theorem after_cut (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (hc : clear (Cut.initial m.flow (closure Ω) L) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      EqOn v.back (run P ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L) ∧
      Short dom c Y I.φ (v.operator dom.isOpen) L := by
  obtain ⟨hs,he,_⟩ := canonical_clear hY (Cut.initial_sub m.flow hL.le) hc
  obtain ⟨v,hv,hb,h⟩ := passage hY (realization dom hY m) hL (positive hY P) hs
  refine ⟨v,hv,?_,h⟩
  rw [hb]
  exact fun _ hx => he (Cut.accepted m.flow hL.le hx).1

end SingleControl.ClearanceBridge
