module
public import SingleControl.SignedSaturation
public import SingleControl.CollarWalk
public import SingleControl.CollarInlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical impulse for each positive collar wave -/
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


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


def level (A : Action w f Ω) : Level U :=
  ⟨A.coeff.toFun,A.coeff.smooth,A.nn,A.coeff.compact,A.coeff.inside⟩

def flipped (A : Action w f Ω) : Switched.Stream := ⟨-A.g.ψ,A.g.smooth.neg⟩

/-- The wave is run backward on the test set. Its reversed stream has
positive sign and matches the original arc, including the zero data off it. -/
theorem wave_weighted (b : CollarWave.Band f Ω E δ R)
    (A : Action (a₀.standard B ho hi) f Ω) :
    Weighted p ((level A).signal p) (flipped A) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change planarLap (-A.g.ψ) x = 0
    simpa [neg_one_smul,show planarLap A.g.ψ x = 0 from A.harmonic x hx] using
      lap_scale (-1) A.g.smooth x
  · intro y hy
    change -A.g.ψ (c.ξ y) = p.u y ^ 2 * (p.u y * A.coeff (p.u y))
    rw [← a₀.point y (Ioo_subset_Icc_self hy),A.trace]
    change -(-(fullTrace f θ p.u (θ+y))^2 * fullTrace f θ p.u (θ+y) *
      A.coeff (fullTrace f θ p.u (θ+y))) = _
    rw [a₀.exact_trace hy]
    ring
  intro x hx hn
  rw [b.wall] at hx
  obtain ⟨s,rfl⟩ := hx
  have hz : fullTrace f θ p.u s = 0 := by
    change p.u (label f θ s) = 0
    apply p.in_off
    intro hy
    exact hn ⟨_,hy,(a₀.point_of_positive (s := s) (p := p) (p.in_pos _ hy)).symm⟩
  change -A.g.ψ (f.point s) = 0
  rw [A.trace]
  change -(-(fullTrace f θ p.u s)^2 * fullTrace f θ p.u s * A.coeff (fullTrace f θ p.u s)) = 0
  simp [hz]

theorem wave_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (A : Action (a₀.standard B ho hi) f Ω) (hc : IsCompact C) (hC : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc (0:ℝ) 1, A.path (-1) x r ∉ inlet c) :
    Move dom p Y C (A.flow.Φ (-1)) ∧ MapsTo (A.flow.Φ (-1)) C (closure Ω) := by
  let g := SingleControl.Chart.reverse A.flow
  have hw := wave_weighted b A
  have hz : EqOn g.Z (Extension.field (flipped A).ψ) (closure Ω) :=
    fun x hx => g.agree x hx
  have hg := positive_source (g := g) hw hz
  have hs' : ∀ x ∈ C, ∀ r ∈ Icc (0:ℝ) 1, g.Φ r x ∉ inlet c := by
    intro x hx r hr
    change A.flow.Φ (-r) x ∉ inlet c
    simpa only [Action.path,neg_one_mul] using hs x hx r hr
  refine subdivide g ?_ hc hC zero_le_one hs'
  intro D hD hD' d hd hclear
  have hm := positive_move (dom := dom) (g := g) hY (level_cone p (level A)).1
    (level_cone p (level A)).2 hw hd hz hD hD' hclear
  exact ⟨hm,SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
    (disjoint c) (.flow g hg d hclear) hD'⟩

end SingleControl.Signed
