module
public import SingleControl.ClearanceBridgeGeometry

/-! # Level selectors and individually available traces as physical fields -/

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

variable {q : ℝ → ℝ} {s : Switched.Stream}

/-- A coefficient on inlet arclength before multiplication by the
square of the density. The second constructor permits both signs and
requires availability only for the individual trace. -/
inductive Direction (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p) :
    (ℝ → ℝ) → Prop
  | level (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hn : ∀ r, 0 ≤ f r)
      (hp : tsupport f ⊆ Ioi (0:ℝ)) :
      Direction dom p Y I (fun y => I.φ y * f (p.u y))
  | available (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : tsupport g ⊆ Ioo 0 c.L)
      (h : JointWall.Available dom c Y I.φ g) (r : ℝ) :
      Direction dom p Y I (r • g)

theorem Direction.trace (h : Direction dom p Y I q) : Inlet.Trace c q := by
  cases h with
  | level f hf hn hp =>
    exact ⟨I.trace.smooth.mul (hf.comp p.smooth_u),fun y hy => by rw [I.trace.off _ hy,zero_mul]⟩
  | available g hg hp h r =>
    refine ⟨hg.const_smul r,?_⟩
    intro y hy
    rw [Pi.smul_apply,image_eq_zero_of_notMem_tsupport (fun h => hy (hp h)),smul_zero]

theorem Direction.weighted (h : Direction dom p Y I q) :
    ∃ s : Switched.Stream, Weighted p q s := Signed.weighted_stream dom p h.trace

theorem Direction.probe (h : Direction dom p Y I q) (hY : ProfileLift p Y)
    (hs : Weighted p q s) : ∃ k : Probe I, k.s = s := by
  have ht := h.trace
  cases h with
  | level f hf hn hp =>
    have hh : Signed.Positive p I.φ (fun y => I.φ y * f (p.u y)) :=
      ⟨f,hf.continuous.measurable,hn,fun _ => rfl⟩
    refine ⟨positiveProbe hh ht hs ?_,rfl⟩
    intro y hy
    have hu := tsupport_mul_subset_right (f := I.φ) (g := f ∘ p.u) hy
    exact Inlet.positive_preimage p (hp (tsupport_comp_subset_preimage f p.smooth_u.continuous hu)) rfl
  | available g hg hp hav r =>
    have hsp : tsupport (r • g) ⊆ Ioo 0 c.L :=
      (tsupport_smul_subset_right (f := fun _ => r) (g := g)).trans hp
    refine ⟨⟨s,trace_ends hs hsp,?_⟩,rfl⟩
    intro d Z hZ C t hc hi ht' f hs'
    have hz : f.Z ∈ probes d p Z I := extended_mem hY (Signed.scalar hav r) ht hs d Z hZ
    refine subdivide f ?_ hc hi ht' hs'
    intro D hD hD' r hr hsafe
    exact ⟨probe_move hZ hD hD' (.flow f hz r hsafe),
      SingleControl.Chart.preserve d (Signed.inlet_closed c).isOpen_compl (Signed.disjoint c)
        (.flow f (probes_sub hz) r hsafe) hD'⟩

/-- A physical field with an arbitrary Lipschitz extension. Its
trajectory is recorded backwards, as required by the pullback formula. -/
structure Leg (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (I : Law p) where
  q : ℝ → ℝ
  permitted : Direction dom p Y I q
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

theorem lip_of_global {Z : Plane → Plane} {M} (h : LipschitzWith M Z) (C : Set Plane)
    (_ : IsCompact C) : ∃ M, LipschitzOnWith M (-Z) C := by
  refine ⟨M,LipschitzWith.lipschitzOnWith ?_⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [Pi.neg_apply,Pi.neg_apply,dist_neg_neg]
    exact h.dist_le_mul x y

theorem Direction.leg (h : Direction dom p Y I q) (ht : 0 ≤ t) :
    ∃ g : Leg dom p Y I, g.q = q ∧ g.duration = t := by
  obtain ⟨s,hs⟩ := h.weighted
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

variable (g : Leg dom p Y I)

def Leg.canonical (hY : ProfileLift p Y) : Probe I :=
  (g.permitted.probe hY g.trace).choose

theorem Leg.field (hY : ProfileLift p Y) :
    EqOn (motion dom p (g.canonical hY)).Z (-g.Z) (closure Ω) := by
  have he : (g.canonical hY).s = g.s := (g.permitted.probe hY g.trace).choose_spec
  intro x hx
  rw [(motion dom p (g.canonical hY)).agree _ hx,he,Pi.neg_apply,g.agrees hx,
    Pi.neg_apply,neg_neg]

end SingleControl.ClearanceBridge
