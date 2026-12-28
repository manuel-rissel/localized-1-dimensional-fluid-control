module
public import SingleControl.TraceTransportBracket

/-! # Interleaving physical velocity fields with both signs of their Lie bracket -/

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

/-- A physical velocity whose reverse is an admissible probe. -/
def Follows (dom : Domain Ω Γ) (p : Densities c) (I : Law p) (Z : Plane → Plane) :=
  ∃ k : Probe I, EqOn (-(motion dom p k).Z) Z (closure Ω)

theorem direction (hY : ProfileLift p Y) (h : ClearanceBridge.Direction dom p Y I q)
    (hs : Weighted p q s) : Follows dom p I (-Extension.field s.ψ) := by
  obtain ⟨k,hk⟩ := h.probe hY hs
  exact ⟨k,fun x hx => by rw [Pi.neg_apply,(motion dom p k).agree x hx,hk,Pi.neg_apply]⟩

theorem both_brackets (hY : ProfileLift p Y) (hq : Available dom c Y I.φ q)
    (ht : Inlet.Trace c q) (hs : Weighted p q s) (hq' : Available dom c Y I.φ q')
    (ht' : Inlet.Trace c q') (hr : Weighted p q' z)
    (hp : tsupport q ⊆ Ioo 0 c.L) (hp' : tsupport q' ⊆ Ioo 0 c.L) :
    let X := -Extension.field s.ψ
    let Z := -Extension.field z.ψ
    Follows dom p I (Bracket.commutator X Z) ∧
      Follows dom p I (-Bracket.commutator X Z) := by
  dsimp only
  rw [← commutator_swap]
  exact ⟨TraceTransport.bracket_probe hY hq ht hs hq' ht' hr hp hp',
    TraceTransport.bracket_probe hY hq' ht' hr hq ht hs hp' hp⟩

theorem Follows.congr (h : Follows dom p I X) (he : EqOn X Z (closure Ω)) :
    Follows dom p I Z := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans he⟩

/-- One physical leg using the supplied Lipschitz extension, with time
read in the reverse direction as in the vorticity pullback. -/
structure Track (dom : Domain Ω Γ) (p : Densities c) (I : Law p) where
  Z : Plane → Plane
  valid : Follows dom p I Z
  lip : ∀ C, IsCompact C → ∃ M, LipschitzOnWith M (-Z) C
  duration : ℝ
  pos : 0 ≤ duration
  path : ℝ → Plane → Plane
  start : ∀ x, path 0 x = x
  curve : ∀ x t, HasDerivAt (fun r => path r x) (-Z (path t x)) t

theorem Follows.track (h : Follows dom p I X) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : Track dom p I, EqOn g.Z X (closure Ω) ∧ g.duration = t := by
  obtain ⟨k,hk⟩ := h
  let f := motion dom p k
  refine ⟨⟨-f.Z,⟨k,fun _ _ => rfl⟩,?_,t,ht,f.Φ,f.identity,?_⟩,hk,rfl⟩
  · intro C hc
    obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Plane)
    obtain ⟨M,hM⟩ := f.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
    rw [neg_neg]
    exact ⟨M,hM.mono hR⟩
  intro x r
  rw [Pi.neg_apply,neg_neg]
  exact f.curve x r

def Track.canonical (g : Track dom p I) := g.valid.choose

theorem Track.field (g : Track dom p I) :
    EqOn (motion dom p g.canonical).Z (-g.Z) (closure Ω) := by
  intro x hx
  have he := g.valid.choose_spec hx
  simp only [Pi.neg_apply] at he
  rw [Pi.neg_apply,← he,neg_neg]
  rfl

end SingleControl.TraceTransport
