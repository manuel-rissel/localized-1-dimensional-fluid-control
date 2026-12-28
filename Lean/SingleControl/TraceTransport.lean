module
public import SingleControl.TraceTransportTerminal

/-! # Physical travel from single-member availability in the velocity norm -/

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

open ClearanceBridge

theorem available_direction (hY : ProfileLift p Y)
    (hq : Reflection.AvailableList dom c Y I.φ (fun _ : Fin 1 => q))
    (hs : ContDiff ℝ ∞ q) (hp : tsupport q ⊆ Ioo 0 c.L) (r : ℝ) :
    Direction dom p Y I (r • q) :=
  .available q hs hp (hq.single hY) r

/-- Only two separate instances of single-member availability are used.
The harmonic streams have the unmodified Dirichlet data, and the two
bracket fields are measured everywhere up to the wall. -/
theorem signed_pair (hY : ProfileLift p Y)
    (hq : Reflection.AvailableList dom c Y I.φ (fun _ : Fin 1 => q))
    (hq' : Reflection.AvailableList dom c Y I.φ (fun _ : Fin 1 => q'))
    (hs : ContDiff ℝ ∞ q) (hp : tsupport q ⊆ Ioo 0 c.L)
    (hs' : ContDiff ℝ ∞ q') (hp' : tsupport q' ⊆ Ioo 0 c.L) :
    ∃ s z : Switched.Stream, Weighted p q s ∧ Weighted p q' z ∧
      let X := -Extension.field s.ψ
      let Z := -Extension.field z.ψ
      Follows dom p I X ∧ Follows dom p I Z ∧
      Follows dom p I (Bracket.commutator X Z) ∧
      Follows dom p I (-Bracket.commutator X Z) := by
  have hd : Direction dom p Y I q := by
    simpa only [one_smul] using available_direction hY hq hs hp 1
  have he : Direction dom p Y I q' := by
    simpa only [one_smul] using available_direction hY hq' hs' hp' 1
  obtain ⟨s,hu⟩ := hd.weighted
  obtain ⟨z,hv⟩ := he.weighted
  exact ⟨s,z,hu,hv,direction hY hd hu,direction hY he hv,
    both_brackets hY (hq.single hY) hd.trace hu (hq'.single hY) he.trace hv hp hp'⟩

variable {A : Type} [TopologicalSpace A] {G : A → Leg dom p Y I}

/-- Continuity of the signed fields and durations implies exactly the
family hypothesis for Vary.clear_strong. No exterior regularity in
the parameter is used. -/
theorem continuous_fields (hd : Continuous (fun i => (G i).duration))
    (hj : Continuous (fun z : A × (closure Ω) => (G z.1).Z z.2)) :
    Vary.Family G :=
  (hd.comp continuous_fst).smul hj.neg

/-- Continuity of the velocity family is enough even when the
representations by individual available traces vary arbitrarily. -/
theorem varying_available (hY : ProfileLift p Y) (g : A → ℝ → ℝ) (r T : A → ℝ)
    (hg : ∀ i, Reflection.AvailableList dom c Y I.φ (fun _ : Fin 1 => g i))
    (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hp : ∀ i, tsupport (g i) ⊆ Ioo 0 c.L)
    (ht : ∀ i, 0 ≤ T i) (hd : Continuous T)
    (s : A → Switched.Stream) (hw : ∀ i, Weighted p (r i • g i) (s i))
    (hj : Continuous (fun z : A × (closure Ω) => Extension.field (s z.1).ψ z.2)) :
    ∃ G : A → Leg dom p Y I, Vary.Family G ∧
      ∀ i, (G i).q = r i • g i ∧ (G i).duration = T i ∧
        EqOn (G i).Z (-Extension.field (s i).ψ) (closure Ω) := by
  choose G hq ht' using fun i =>
    (available_direction hY (hg i) (hs i) (hp i) (r i)).leg (ht i)
  have he (i) : EqOn (G i).Z (-Extension.field (s i).ψ) (closure Ω) := by
    have hv := (G i).trace
    rw [hq i] at hv
    intro x hx
    rw [(G i).agrees hx,Pi.neg_apply,Pi.neg_apply,Signed.field_unique dom hv (hw i) hx]
  refine ⟨G,continuous_fields ?_ ?_,fun i => ⟨hq i,ht' i,he i⟩⟩
  · simpa only [ht'] using hd
  exact hj.neg.congr (fun z => (he z.1 z.2.property).symm)

end SingleControl.TraceTransport
