module
public import SingleControl.ClearanceZeroFlow
public import SingleControl.ClearanceLevelLeg

/-! # Reading back a zero-profile list in the cut region -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Reversal

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}

def LevelLeg.toZero (g : LevelLeg p 0) : ZeroLeg Ω :=
  ⟨g.s,g.trace.1,weighted_zero_mul_boundary (p := p) (f := fun y => g.coeff (p.u y)) g.trace,
    g.Z,g.agrees,g.lip,g.duration,g.pos,g.path,g.start,g.curve⟩

theorem LevelLeg.follow_zero (dom : Domain Ω Γ) (P : List (LevelLeg p 0)) {x : Plane}
    (hx : x ∈ closure Ω) : follow P x = x := by
  have h : follow P = zeroRun (P.map toZero) := by
    induction P with
    | nil => rfl
    | cons g P ih =>
      exact congrArg (fun f : Plane → Plane => f ∘ g.path g.duration) ih
  rw [h]
  exact zeroRun_eq dom _ hx

theorem LevelLeg.cut_formula (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y)
    {L : ℝ} (hL : 0 < L) (P : List (LevelLeg p 0)) (u : Scalar Ω) :
    ⇑((Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen u) =ᵐ[volume.restrict Ω]
      (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
        (fun x => u (follow P (m.flow.Φ (-L) x))) := by
  rw [Cut.image]
  let v := Cut.last m.flow dom.isOpen L hL.le
  refine (v.act_ae dom.isOpen u).trans (Eventually.of_forall fun x => ?_)
  unfold Cut.Passage.apply
  have ha : v.active = Cut.finalSet m.flow Ω L := rfl
  rw [ha]
  by_cases hx : x ∈ Cut.finalSet m.flow Ω L
  · have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
    have hs : m.flow.Φ (-L) x ∈ closure Ω := hi (Cut.accepted m.flow hL.le hx).1
    rw [indicator_of_mem hx,indicator_of_mem hx,follow_zero dom P hs]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

end SingleControl.ClearanceBridge
