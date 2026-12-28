module
public import SingleControl.Theorems.ZeroTraceLeg

/-! # Backward evaluation of mixed finite lists -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open SingleControl.Reversal
variable {A : Type}

/-- The last cut is evaluated first. Each motion is then read backwards. -/
def follow : List (Leg dom p Y φ) → Plane → Plane
  | [] => id
  | g :: P => follow P ∘ g.path g.duration

def safe (C : Set Plane) : List (Leg dom p Y φ) → Prop
  | [] => True
  | g :: P => (∀ x ∈ C, ∀ t ∈ Icc 0 g.duration, g.path t x ∉ inlet c) ∧
      safe (g.path g.duration '' C) P

def atParam (P : List (A → Leg dom p Y φ)) (i : A) := P.map (fun F => F i)

/-- Only the duration-weighted field on the closed fluid needs to vary
continuously. This includes compact smooth families and zero durations. -/
def family [TopologicalSpace A] (F : A → Leg dom p Y φ) : Prop :=
  Continuous (fun q : A × (closure Ω) => (F q.1).duration • (-(F q.1).Z q.2))

theorem continuous_family [TopologicalSpace A] {F : A → Leg dom p Y φ}
    (hd : Continuous (fun i => (F i).duration))
    (hz : Continuous (fun q : A × closure Ω => (F q.1).Z q.2)) : family F :=
  (hd.comp continuous_fst).smul hz.neg

theorem zero_family [TopologicalSpace A] (hY : ProfileLift p Y) (F : A → Leg dom p Y 0) :
    family F := by
  refine (continuous_const (y := (0 : Plane))).congr ?_
  intro q
  rw [(F q.1).field_zero hY q.2.property,neg_zero,smul_zero]

theorem stationary_list (hY : ProfileLift p Y) (P : List (Leg dom p Y 0)) {x : Plane}
    (hx : x ∈ closure Ω) : follow P x = x := by
  induction P with
  | nil => rfl
  | cons g P ih =>
    change follow P (g.path g.duration x) = x
    rw [g.stationary hY hx g.pos]
    exact ih

theorem stationary_cut (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    {L : ℝ} (hL : 0 < L) (P : List (Leg dom p Y 0)) (u : Scalar Ω) :
    (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator (fun x => u (m.flow.Φ (-L) x)) =
      (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
        (fun x => u (follow P (m.flow.Φ (-L) x))) := by
  rw [Cut.image]
  funext x
  by_cases hx : x ∈ Cut.finalSet m.flow Ω L
  · have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
    have hs : m.flow.Φ (-L) x ∈ closure Ω := hi (Cut.accepted m.flow hL.le hx).1
    rw [indicator_of_mem hx,indicator_of_mem hx,stationary_list hY P hs]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

variable (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hn : ∃ r, φ r ≠ 0)

def liftList (P : List (A → Leg dom p Y φ)) :=
  P.map (fun F i => (F i).lift hY hφ hn)

theorem lift_family [TopologicalSpace A] {P : List (A → Leg dom p Y φ)}
    (hf : ∀ g ∈ P, family g) :
    ∀ g ∈ liftList hY hφ hn P, ClearanceBridge.Vary.Family g := by
  intro g hg
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hg
  exact hf F hF

theorem lift_safe (i : A) (C : Set Plane) (P : List (A → Leg dom p Y φ)) :
    safe C (atParam P i) →
      ClearanceBridge.clear C (ClearanceBridge.Vary.atIndex (liftList hY hφ hn P) i) := by
  induction P generalizing C with
  | nil => exact fun _ => trivial
  | cons F P ih =>
    intro h
    exact ⟨h.1,ih _ h.2⟩

theorem lift_follow (i : A) (P : List (A → Leg dom p Y φ)) :
    ClearanceBridge.run (ClearanceBridge.Vary.atIndex (liftList hY hφ hn P) i) =
      follow (atParam P i) := by
  induction P with
  | nil => rfl
  | cons F P ih =>
    exact congrArg (fun f : Plane → Plane => f ∘ (F i).path (F i).duration) ih

end SingleControl.Theorems.ZeroTrace
