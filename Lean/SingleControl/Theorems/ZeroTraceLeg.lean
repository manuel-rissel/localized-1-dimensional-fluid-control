module
public import SingleControl.Theorems.ZeroTraceObstruction
public import SingleControl.Theorems.Reversal
public import SingleControl.Reflection

/-! # Level and signed motions for every inlet profile

A signed direction asks for availability of just the one supplied
arclength trace in the physical velocity norm. The coefficient may
have either sign and may pass through zero.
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
variable {q : ℝ → ℝ} {t : ℝ}

theorem single_zero (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (ha : Reflection.AvailableList dom c Y 0 (fun _ : Fin 1 => φ)) : φ = 0 :=
  available_zero hY hφ (ha.single hY)

inductive Direction (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) :
    (ℝ → ℝ) → Prop
  | level (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hn : ∀ r, 0 ≤ f r)
      (hp : tsupport f ⊆ Ioi (0:ℝ)) :
      Direction dom p Y φ (fun y => φ y * f (p.u y))
  | available (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : tsupport g ⊆ Ioo 0 c.L)
      (ha : Reflection.AvailableList dom c Y φ (fun _ : Fin 1 => g)) (r : ℝ) :
      Direction dom p Y φ (r • g)

theorem Direction.trace (h : Direction dom p Y φ q) (hφ : Inlet.Trace c φ) :
    Inlet.Trace c q := by
  cases h with
  | level f hf hn hp =>
    exact ⟨hφ.smooth.mul (hf.comp p.smooth_u),fun y hy => by rw [hφ.off _ hy,zero_mul]⟩
  | available g hg hp ha r =>
    refine ⟨hg.const_smul r,?_⟩
    intro y hy
    rw [Pi.smul_apply,image_eq_zero_of_notMem_tsupport (fun h => hy (hp h)),smul_zero]

theorem Direction.vanish (h : Direction dom p Y 0 q) (hY : ProfileLift p Y) : q = 0 := by
  cases h with
  | level f hf hn hp => exact funext fun _ => zero_mul _
  | available g hg hp ha r =>
    have ht : Inlet.Trace c g :=
      ⟨hg,fun _ hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hp h))⟩
    rw [single_zero hY ht ha,smul_zero]

theorem Direction.lift (h : Direction dom p Y φ q) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hn : ∃ r, φ r ≠ 0) :
    ClearanceBridge.Direction dom p Y ⟨φ,hφ,hn⟩ q := by
  cases h with
  | level f hf hpos hp => exact .level f hf hpos hp
  | available g hg hp ha r => exact .available g hg hp (ha.single hY) r

/-- A motion records an actual backward trajectory of any admissible extension.
Its duration is nonnegative. The sign belongs to the chosen direction. -/
structure Leg (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) where
  q : ℝ → ℝ
  permitted : Direction dom p Y φ q
  s : Switched.Stream
  trace : Weighted p q s
  Z : Plane → Plane
  agrees : EqOn Z (-Extension.field s.ψ) (closure Ω)
  lip : ∀ C, IsCompact C → ∃ M, LipschitzOnWith M (-Z) C
  duration : ℝ
  pos : 0 ≤ duration
  path : ℝ → Plane → Plane
  start : ∀ x, path 0 x = x
  curve : ∀ x t, HasDerivAt (fun r => path r x) (-Z (path t x)) t

theorem Direction.leg (h : Direction dom p Y φ q) (hφ : Inlet.Trace c φ) (ht : 0 ≤ t) :
    ∃ g : Leg dom p Y φ, g.q = q ∧ g.duration = t := by
  obtain ⟨s,hs⟩ := Signed.weighted_stream dom p (h.trace hφ)
  let f := s.extend dom.bounded.closure
  refine ⟨⟨q,h,s,hs,-f.Z,fun x hx => congrArg Neg.neg (f.agree x hx),?_,
    t,ht,f.Φ,f.identity,?_⟩,rfl,rfl⟩
  · intro C hc
    obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Plane)
    obtain ⟨M,hM⟩ := f.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
    rw [neg_neg]
    exact ⟨M,hM.mono hR⟩
  intro x r
  rw [Pi.neg_apply,neg_neg]
  exact f.curve x r

def Leg.lift (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hn : ∃ r, φ r ≠ 0)
    (g : Leg dom p Y φ) : ClearanceBridge.Leg dom p Y ⟨φ,hφ,hn⟩ :=
  ⟨g.q,g.permitted.lift hY hφ hn,g.s,g.trace,g.Z,g.agrees,g.lip,
    g.duration,g.pos,g.path,g.start,g.curve⟩

def Leg.toZero (hY : ProfileLift p Y) (g : Leg dom p Y 0) : ClearanceBridge.ZeroLeg Ω :=
  ⟨g.s,g.trace.1,ClearanceBridge.weighted_zero_boundary
    (Eq.mp (congrArg (fun q => Weighted p q g.s) (g.permitted.vanish hY)) g.trace),
    g.Z,g.agrees,g.lip,g.duration,g.pos,g.path,g.start,g.curve⟩

theorem Leg.stationary (hY : ProfileLift p Y) (g : Leg dom p Y 0)
    {x : Plane} (hx : x ∈ closure Ω) (ht : 0 ≤ t) : g.path t x = x :=
  (g.toZero hY).path_eq dom hx ht

theorem Leg.field_zero (hY : ProfileLift p Y) (g : Leg dom p Y 0)
    {x : Plane} (hx : x ∈ closure Ω) : g.Z x = 0 :=
  neg_eq_zero.mp ((g.toZero hY).field_eq_zero dom hx)

end SingleControl.Theorems.ZeroTrace
