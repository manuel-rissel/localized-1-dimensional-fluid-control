module
public import SingleControl.SignedProbeWord
public import SingleControl.LinearFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strong terminal comparison for a limiting bracket flow -/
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


variable {q : Extension.Flow (closure Ω) ψ} {T L : ℝ} {m : Cut.OutwardLift p Y}

/-- Uniform approximation on compact subsets by signed probes and
their commutators suffices. Only trajectories of the limiting field
need to be checked for clearance. -/
def Generated (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (Z : Plane → Plane) :=
  ApproximatesOn (probes dom p Y) (inlet c)ᶜ (inlet_closed c).isOpen_compl (closure Ω) Z

theorem bracket {σ : Plane → ℝ} (g : Extension.Flow K χ) (h : Extension.Flow D σ)
    (hg : g.Z ∈ probes dom p Y) (hh : h.Z ∈ probes dom p Y)
    (he : EqOn (commutator g.Z h.Z) q.Z ((inlet c)ᶜ ∩ closure Ω)) :
    Generated dom p Y q.Z :=
  (ApproximatesOn.of_mem (bracket_mem g h (inlet_closed c).isOpen_compl hg hh)).congr he

theorem Generated.words (ha : Generated dom p Y q.Z) (hc : IsCompact C)
    (hi : C ⊆ closure Ω) (hT : 0 ≤ T)
    (hs : ∀ x ∈ C, ∀ t ∈ Icc 0 T, q.Φ t x ∉ inlet c) (he : 0 < ε) :
    ∃ b, Moves (probes dom p Y) (inlet c)ᶜ C b ∧
      ∀ x ∈ C, dist (b x) (q.Φ T x) < ε := by
  have hw (b) (hb : Moves (probes dom p Y) (inlet c)ᶜ C b) :
      MapsTo b C (closure Ω) :=
    SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl (disjoint c)
      (move_sub hb probes_sub) hi
  exact realize_in q (inlet_closed c).isOpen_compl isClosed_closure hw ha hc hT hs he

theorem Generated.closed (ha : Generated dom p Y q.Z) {x : Plane} (hx : x ∈ closure Ω)
    (hT : 0 ≤ T) (hs : ∀ t ∈ Icc 0 T, q.Φ t x ∉ inlet c) : q.Φ T x ∈ closure Ω := by
  apply isClosed_closure.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hi := singleton_subset_iff.mpr hx
  obtain ⟨b,hb,hclose⟩ := ha.words (q := q) isCompact_singleton hi hT
    (by simpa using hs) he
  have hm := SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl (disjoint c)
    (move_sub hb probes_sub) hi
  exact ⟨b x,hm (mem_singleton x),by rw [dist_comm]; exact hclose x (mem_singleton x)⟩

theorem Generated.inside (ha : Generated dom p Y q.Z) {x : Plane} (hx : x ∈ Ω)
    (hT : 0 ≤ T) (hs : ∀ t ∈ Icc 0 T, q.Φ t x ∉ inlet c) : q.Φ T x ∈ Ω := by
  have hi : Icc 0 T ×ˢ {x} ⊆ (joint q) ⁻¹' (inlet c)ᶜ := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change y = x at hy
    exact hy.symm ▸ hs r hr
  obtain ⟨V,W,_,hW,hv,hw,hs'⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton ((inlet_closed c).isOpen_compl.preimage q.joint.continuous) hi
  have hc : Continuous (q.Φ (-T)) := q.joint.continuous.comp
    (continuous_const.prodMk continuous_id)
  apply SingleControl.Chart.regular_open dom
  rw [mem_interior_iff_mem_nhds]
  have ht : q.Φ (-T) (q.Φ T x) ∈ Ω ∩ W := by
    rw [← q.group,neg_add_cancel,q.identity]
    exact ⟨hx,hw (mem_singleton _)⟩
  filter_upwards [hc.continuousAt.eventually ((dom.isOpen.inter hW).eventually_mem ht)] with y hy
  have h := ha.closed (q := q) (subset_closure hy.1) hT
    (fun r hr => @hs' (r,q.Φ (-T) y) ⟨hv hr,hy.2⟩)
  rwa [← q.group,add_neg_cancel,q.identity] at h

end SingleControl.Signed
