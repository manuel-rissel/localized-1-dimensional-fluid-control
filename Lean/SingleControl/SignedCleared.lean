module
public import SingleControl.SignedExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical cut with quantitative endpoint clearance -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


open MeasureTheory Cut
local notation "μ" => volume.restrict Ω

/-- Physical realization, closed-inlet avoidance and quantitative
endpoint clearance are witnessed by one and the same harmonic lift. -/
theorem cleared_cut (dom : Domain Ω Γ) (hY : ProfileLift p Y) :
    ∃ u : OutwardLift p Y, realizes u dom ∧ Clears u ∧ ∃ k, EndClear u k := by
  let pa : GatePair := p.gates
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  obtain ⟨w⟩ := h.harmonic_lifts h.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := w.trace_lifts h hd.oriented
  have hs : ⇑Y =ᵐ[μ] fun x => -vector (outwardField w x) := by
    rw [← same_lift dom hY hd j]
    filter_upwards [j.first_ae,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
    change j.velocity.first.val 0 x = _
    rw [hx,outwardField,Pi.neg_apply,(Pulse.firstFlow w).agree _ (subset_closure hx'),
      show vector (-Extension.field w.first.ψ x) = -vector (Extension.field w.first.ψ x)
        from map_neg vectorEquiv _,neg_neg]
  obtain ⟨k,hk,hk'⟩ := both_exits dom hd w
  refine ⟨⟨_,_,outward w,_,Pulse.firstFlow w,by simp,(Pulse.firstFlow w).smooth.neg,hs,outward_normal p hd w⟩,?_,inlet_clear hd w,⟨k,hk,hk'⟩⟩
  intro ν L b hν hL hb Q hc P hp ε he
  filter_upwards [last_cut j hν hL hb hc hp he] with δ hδ
  refine ⟨hδ.1,hδ.2.1,?_⟩
  intro f hf x
  obtain ⟨⟨s,hg⟩,ha⟩ := hδ.2.2 f hf x
  exact ⟨s.z b,fun _ l => effective_segment dom hY hd j s hg hδ.1 hν hδ.2.1.le (Lp.memLp f) l,
    ha s hg⟩

end SingleControl.Signed
