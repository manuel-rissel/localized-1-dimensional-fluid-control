module
public import SingleControl.Theorems.ZeroTraceList
public import SingleControl.Legs
import SingleControl.SignedIdentify
import SingleControl.SignedTraces

/-! # Lie brackets in the zero-profile case

The component fields vanish on the closed fluid. The derivatives in a
commutator act on zero vectors there, even for extensions which move
exterior points. The supplied trajectory can therefore be used verbatim
in the same finite list as the original fields.
-/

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
variable {Z : Plane → Plane}

/-- Closure under signed combinations, Lie brackets and changes of
extension outside the closed fluid. -/
inductive Generated (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) :
    (Plane → Plane) → Prop
  | direction {q s} (hq : Direction dom p Y 0 q) (hs : Weighted p q s) :
      Generated dom p Y (-Extension.field s.ψ)
  | smul {X} (r : ℝ) (hx : Generated dom p Y X) : Generated dom p Y (r • X)
  | add {X W} (hx : Generated dom p Y X) (hw : Generated dom p Y W) :
      Generated dom p Y (X + W)
  | bracket {X W} (hx : Generated dom p Y X) (hw : Generated dom p Y W) :
      Generated dom p Y (Bracket.commutator X W)
  | congr {X W} (hx : Generated dom p Y X) (he : EqOn X W (closure Ω)) :
      Generated dom p Y W

theorem Leg.generated (g : Leg dom p Y 0) : Generated dom p Y g.Z :=
  .congr (.direction g.permitted g.trace) g.agrees.symm

theorem Generated.vanish (h : Generated dom p Y Z) (hY : ProfileLift p Y) :
    EqOn Z 0 (closure Ω) := by
  intro x hx
  induction h with
  | @direction q s hq hs =>
    rw [hq.vanish hY] at hs
    rw [Pi.neg_apply,Signed.zero_field dom s.smooth
      (ClearanceBridge.weighted_zero_boundary hs) hs.1 hx,Pi.zero_apply,neg_zero]
  | smul r _ ih => rw [Pi.smul_apply,ih,Pi.zero_apply,smul_zero]
  | add _ _ ih ih' => rw [Pi.add_apply,ih,ih',Pi.zero_apply,add_zero]
  | bracket _ _ ih ih' =>
    rw [Bracket.commutator,ih,ih',Pi.zero_apply,map_zero,map_zero,sub_zero]
  | congr _ he ih => exact (he hx).symm.trans ih

theorem zero_direction (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) :
    Direction dom p Y 0 0 := by
  have hs : tsupport (0 : ℝ → ℝ) ⊆ Ioi (0:ℝ) := by simp [tsupport]
  change Direction dom p Y 0 (fun _ => 0)
  simpa only [Pi.zero_apply,zero_mul] using
    (Direction.level (dom := dom) (p := p) (Y := Y) (φ := 0) 0 contDiff_const
      (fun _ => le_rfl) hs)

/-- The given field and its flow are kept everywhere, including outside
the fluid. The Dirichlet representative is identified on the closure. -/
def Generated.asLeg (h : Generated dom p Y Z) (hY : ProfileLift p Y)
    (hl : ∀ C, IsCompact C → ∃ M, LipschitzOnWith M (-Z) C)
    {d : ℝ} (hd : 0 ≤ d) (path : ℝ → Plane → Plane)
    (start : ∀ x, path 0 x = x)
    (curve : ∀ x t, HasDerivAt (fun r => path r x) (-Z (path t x)) t) :
    Leg dom p Y 0 where
  q := 0
  permitted := zero_direction dom p Y
  s := ⟨0,contDiff_const⟩
  trace := Signed.weighted_zero p
  Z := Z
  agrees := by
    intro x hx
    rw [h.vanish hY hx]
    simp [Extension.field]
    rfl
  lip := hl
  duration := d
  pos := hd
  path := path
  start := start
  curve := curve

theorem Generated.leg (h : Generated dom p Y Z) (hY : ProfileLift p Y)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ g : Leg dom p Y 0, EqOn g.Z Z (closure Ω) ∧ g.duration = d := by
  have hφ : Inlet.Trace c 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨g,_,hg⟩ := (zero_direction dom p Y).leg hφ hd
  exact ⟨g,fun _ hx => (g.field_zero hY hx).trans (h.vanish hY hx).symm,hg⟩

end SingleControl.Theorems.ZeroTrace
