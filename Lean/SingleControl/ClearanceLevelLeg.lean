module
public import SingleControl.ClearanceBridgeSelector

/-! # Level selectors for arbitrary signed inlet data
The coefficient and the backward paths are given independently of any
nonvanishing assumption. The path can use any of the allowed extensions.
-/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall SingleControl.TransportBridge
open SingleControl.Reversal SingleControl.SignedRealization
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {Y : H Ω}
  {dom : Domain Ω Γ} {φ : ℝ → ℝ} {A : Type} [TopologicalSpace A]

/-- A single field of the form (gp:fields), supplied with its backward
flow. The stream is harmonic with boundary data f² φ c(f). -/
structure LevelLeg (p : Densities c) (φ : ℝ → ℝ) where
  coeff : ℝ → ℝ
  smooth : ContDiff ℝ ∞ coeff
  nonneg : ∀ r, 0 ≤ coeff r
  support : tsupport coeff ⊆ Ioi (0:ℝ)
  s : Switched.Stream
  trace : Weighted p (fun y => φ y * coeff (p.u y)) s
  Z : Plane → Plane
  agrees : EqOn Z (-Extension.field s.ψ) (closure Ω)
  lip : ∀ C, IsCompact C → ∃ M, LipschitzOnWith M (-Z) C
  duration : ℝ
  pos : 0 ≤ duration
  path : ℝ → Plane → Plane
  start : ∀ x, path 0 x = x
  curve : ∀ x t, HasDerivAt (fun r => path r x) (-Z (path t x)) t

theorem level_leg (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hn : ∀ r, 0 ≤ f r)
    (hp : tsupport f ⊆ Ioi (0:ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : LevelLeg p φ, g.coeff = f ∧ g.duration = t := by
  have hq : Inlet.Trace c (fun y => φ y * f (p.u y)) :=
    ⟨hφ.smooth.mul (hf.comp p.smooth_u),fun y hy => by rw [hφ.off _ hy,zero_mul]⟩
  obtain ⟨s,hs⟩ := Signed.weighted_stream dom p hq
  let e := s.extend dom.bounded.closure
  refine ⟨⟨f,hf,hn,hp,s,hs,-e.Z,fun x hx => congrArg Neg.neg (e.agree x hx),?_,
    t,ht,e.Φ,e.identity,?_⟩,rfl,rfl⟩
  · intro C hc
    obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Plane)
    obtain ⟨M,hM⟩ := e.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
    rw [neg_neg]
    exact ⟨M,hM.mono hR⟩
  intro x r
  rw [Pi.neg_apply,neg_neg]
  exact e.curve x r

namespace LevelLeg

def family (F : A → LevelLeg p φ) : Prop :=
  Continuous (fun i => (F i).duration) ∧
    ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (F q.1).coeff q.2)

/-- Lists start at the cut and proceed backwards. -/
def follow : List (LevelLeg p φ) → Plane → Plane
  | [] => id
  | g :: P => follow P ∘ g.path g.duration

def safe (C : Set Plane) : List (LevelLeg p φ) → Prop
  | [] => True
  | g :: P => (∀ x ∈ C, ∀ t ∈ Icc 0 g.duration, g.path t x ∉ inlet c) ∧
      safe (g.path g.duration '' C) P

def atParam (P : List (A → LevelLeg p φ)) (i : A) := P.map (fun F => F i)

def toLeg (dom : Domain Ω Γ) (Y : H Ω) (hφ : Inlet.Trace c φ) (hn : ∃ z, φ z ≠ 0)
    (g : LevelLeg p φ) : Leg dom p Y ⟨φ,hφ,hn⟩ :=
  ⟨_,.level g.coeff g.smooth g.nonneg g.support,g.s,g.trace,g.Z,g.agrees,g.lip,
    g.duration,g.pos,g.path,g.start,g.curve⟩

variable (dom : Domain Ω Γ) (Y : H Ω) (hφ : Inlet.Trace c φ) (hn : ∃ z, φ z ≠ 0)

def liftList (P : List (A → LevelLeg p φ)) :=
  P.map (fun F i => toLeg dom Y hφ hn (F i))

theorem lift_family {P : List (A → LevelLeg p φ)} (hf : ∀ g ∈ P, family g) :
    ∀ g ∈ liftList dom Y hφ hn P, Vary.ScalarFamily g := by
  intro g hg
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hg
  exact ⟨(hf F hF).1,.inl ⟨fun i => (F i).coeff,fun _ _ => rfl,
    fun i => (F i).smooth,(hf F hF).2⟩⟩

omit [TopologicalSpace A] in
theorem lift_safe (i : A) (C : Set Plane) (P : List (A → LevelLeg p φ)) :
    safe C (atParam P i) → clear C (Vary.atIndex (liftList dom Y hφ hn P) i) := by
  induction P generalizing C with
  | nil => exact fun _ => trivial
  | cons F P ih =>
    intro h
    exact ⟨h.1,ih _ h.2⟩

omit [TopologicalSpace A] in
theorem lift_follow (i : A) (P : List (A → LevelLeg p φ)) :
    run (Vary.atIndex (liftList dom Y hφ hn P) i) = follow (atParam P i) := by
  induction P with
  | nil => rfl
  | cons F P ih =>
    exact congrArg (fun f : Plane → Plane => f ∘ (F i).path (F i).duration) ih

end LevelLeg
end SingleControl.ClearanceBridge
