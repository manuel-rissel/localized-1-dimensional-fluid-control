module
public import SingleControl.TraceTransportCompare

/-! # Cleared transport for ordinary and bracket velocities in either orientation -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.SignedRealization SingleControl.Separate

variable {Ω Γ C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s z : Switched.Stream}
  {q q' : ℝ → ℝ} {I : Law p} {X Z : Plane → Plane}

open SingleControl.TransportBridge MeasureTheory

variable {L : ℝ} {m : Cut.OutwardLift p Y} {v : Cut.Passage Ω}
/-- The list is read backwards from the last cut. -/
def run : List (Track dom p I) → Plane → Plane
  | [] => id
  | g :: P => run P ∘ g.path g.duration

/-- Clearance is imposed on the entire swept set at every intermediate
time, including the two endpoints of every leg. -/
def cleared (C : Set Plane) : List (Track dom p I) → Prop
  | [] => True
  | g :: P => (∀ x ∈ C, ∀ t ∈ Icc 0 g.duration, g.path t x ∉ inlet c) ∧
      cleared (g.path g.duration '' C) P

variable {P : List (Track dom p I)}

def canonical (P : List (Track dom p I)) :=
  P.map fun g => (g.canonical,g.duration)

theorem positive (P : List (Track dom p I)) :
    eligible (canonical P) := by
  intro z hz
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
  exact g.pos

theorem canonical_cleared (hY : ProfileLift p Y) (hi : C ⊆ closure Ω) (hc : cleared C P) :
    path_clear dom p C (canonical P) ∧ EqOn (walk dom p (canonical P)) (run P) C ∧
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
    change path_clear dom p C ((g.canonical,g.duration) :: canonical P) ∧ _
    refine ⟨⟨fun x hx => g.clear hY (hi hx) (hs x hx),?_⟩,?_,?_,?_⟩
    · have he : EqOn ((motion dom p g.canonical).Φ g.duration) (g.path g.duration) C :=
        fun x hx => (hw x hx).1
      rwa [image_congr he]
    · intro x hx
      change walk dom p (canonical P) (g.back g.duration x) = run P (g.path g.duration x)
      rw [(hw x hx).1]
      exact hg (mem_image_of_mem _ hx)
    · exact fun _ hx => hz (mem_image_of_mem _ hx)
    exact fun x hx => hm ⟨mem_image_of_mem _ hx.1,(hw x hx.1).2.2 hx.2⟩

theorem after_cut (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (hc : cleared (Cut.initial m.flow (closure Ω) L) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      EqOn v.back (run P ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L) ∧
      Short dom c Y I.φ (v.operator dom.isOpen) L := by
  obtain ⟨hs,he,_⟩ := canonical_cleared hY (Cut.initial_sub m.flow hL.le) hc
  obtain ⟨v,hv,hb,h⟩ := ClearanceBridge.passage hY
    (ClearanceBridge.realization dom hY m) hL (positive P) hs
  refine ⟨v,hv,?_,h⟩
  rw [hb]
  exact fun _ hx => he (Cut.accepted m.flow hL.le hx).1

theorem pull_formula (m : Cut.OutwardLift p Y) (L : ℝ) (P : List (Track dom p I))
    (ha : v.active = Cut.finalSet m.flow Ω L)
    (hb : EqOn v.back (run P ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L)) (u : Scalar Ω) :
    ⇑(v.operator dom.isOpen u) =ᵐ[volume.restrict Ω]
      (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
        (fun x => u (run P (m.flow.Φ (-L) x))) := by
  rw [Cut.image]
  refine (v.act_ae dom.isOpen u).trans (Eventually.of_forall fun x => ?_)
  unfold Cut.Passage.apply
  rw [ha]
  by_cases hx : x ∈ Cut.finalSet m.flow Ω L
  · rw [indicator_of_mem hx,indicator_of_mem hx,Function.comp_apply,hb hx]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
  {B : A → ℝ → ℝ} {ν T a η ε : ℝ}

/-- The cleared finite transport theorem with compactly indexed incoming
data, body forces and preceding smooth controls. Arbitrary interleavings
with both signs of the Lie bracket are allowed. The list is read from the
cut backwards. Every leg uses its supplied Lipschitz extension. The
coefficient is common to all data and its primitive is computed from
the specified free-interval boundary. -/
theorem available_transport (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hs : cleared (Cut.initial m.flow (closure Ω) L) P)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(A,Solenoidal Ω)) (F : C(A,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Ioo a T ∧
      (∫ t in a..T, β t) = -L ∧
      (∀ t ∈ Icc a T, (∫ s in a..t, β s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(A,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (run P (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,h⟩ := after_cut hY m hL hs
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Short.viscosity h hY I.trace I.nonzero hν ha ht hη hε X F hB
  let W : C(A,Scalar Ω) := ⟨fun k => v.operator dom.isOpen (V k),
    (v.operator dom.isOpen).continuous.comp V.continuous⟩
  exact ⟨β,hβ.piece.smooth,hβ.piece.compact,hβ.piece.support,(ClearanceBridge.totals hβ ha).1,
    (ClearanceBridge.totals hβ ha).2,V,Z,W,hV,hZ,fun k => ⟨pull_formula m L P hv hw _,hc k⟩⟩

end SingleControl.TraceTransport
