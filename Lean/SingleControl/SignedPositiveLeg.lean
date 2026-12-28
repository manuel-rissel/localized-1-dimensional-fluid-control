module
public import SingleControl.SignedPositive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical pair for each nonnegative level multiplier -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Wall
variable {q : ℝ → ℝ} {D : Chart Ω (frontier Ω)} {σ : ℝ}

theorem positive_push (hψ : Inlet.Trace c (φ+q)) (hn : ∃ y, (φ+q) y ≠ 0)
    {m : @HarmonicLifts (Wall.pair p hψ hn) _ _ D}
    (j : @TraceLifts (Wall.pair p hψ hn) _ _ D m)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (hD : c.Aligned D) (h : ConeRealization dom p Y φ)
    (hq : Positive p φ q) (hσ : 0 < σ) :
    CopiesLeg dom c Y φ (@pushRun _ _ (Wall.pair p hψ hn) D m j 1 (2/3) σ) σ (σ+σ) := by
  let pa : GatePair := Wall.pair p hψ hn
  intro T a d ha hd ht K _ _ _ X F
  obtain ⟨f,hf⟩ := joint_drive ha hd.le ht F
  obtain ⟨V,hV⟩ := family_evolution j hd X hf (regular_zero _)
    (density_push.regular hd continuous_id a σ).scale
  refine copies_of_margins hd V (fun k => push_origin j hd (hV _ k)) ?_
  intro r hr ε hε
  have hc := density_push.control σ hd hr
  obtain ⟨g,hg⟩ := joint_trace hψ hc.smooth.continuous d
  refine realize_positive h hq hY hφ ha hd hσ hε hf hr hg (Z := V.curry r) ?_
  intro k
  obtain ⟨s,hs,he⟩ := hV r k
  rw [hY.unique (profile_lift p hψ hn hD j) dom]
  exact push_reads dom hD hψ rfl hd hc (force_interval ha ht (F k)) (hf k) hg s hs he

theorem positive_weighted (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0) (hq : Positive p φ q)
    (hψ : Inlet.Trace c (φ+q)) :
    ∃ g : Switched.Stream, Weighted p (φ+q) g ∧
      ∃ B : Extension.Flow (closure Ω) (-g.ψ),
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ ∀ S : ℝ, 0 < S → Played dom c Y φ B S := by
  obtain ⟨u,_,_⟩ := Cut.clearing_cut dom hY
  obtain ⟨D,hD⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  have lifts (pa : GatePair) : ∃ m : @HarmonicLifts pa _ _ D,
      Nonempty (@TraceLifts pa _ _ D m) := by
    obtain ⟨m⟩ := h.harmonic_lifts h.dirichlet_solver hD.oriented hD.embedded
    exact ⟨m,m.trace_lifts h hD.oriented⟩
  obtain ⟨m₀,⟨j₀⟩⟩ := lifts p.gates
  have hcone : ConeRealization dom p Y φ := by
    intro T η ε
    exact Cone.Passive.realization dom hY hφ hne
  have hn := hq.nonzero hne
  obtain ⟨m,⟨j⟩⟩ := lifts (Wall.pair p hψ hn)
  obtain ⟨g,hg,B,hB,hpair⟩ := weighted_travel hψ hn hD j dom hY u j₀ zero_lt_one
  refine ⟨g,hg,B,hB,?_⟩
  intro S hS C hC hp l r hw hb hs
  exact hpair.before dom hB (isCompact_Icc.image c.smooth.continuous).isClosed
    (inlet_on_wall dom c) (inlet_nonempty c) hC hp hS hw hb hs
    (fun _ hσ => positive_push hψ hn j hY hφ hD hcone hq hσ)
    (fun _ hσ => copies_pull j₀ hY hφ hD hcone hσ)

end SingleControl.Signed
