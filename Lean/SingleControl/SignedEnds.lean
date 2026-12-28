module
public import SingleControl.SignedTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common endpoint neighborhood before selection of wave coefficients -/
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


open SingleControl.Separate

theorem probe_ends (dom : Domain Ω Γ) (p : Densities c) {Z : Set (ℝ → ℝ)}
    (k : Probe I) (hk : Probe.permitted p Z k) :
    ∃ V, Ends c V ∧ ∀ x ∈ frontier Ω, x ∈ V → (stream dom p k).ψ x = 0 := by
  cases k with
  | single l =>
    have hi : tsupport (l.signal p) ⊆ Ioo 0 c.L := by
      intro y hy
      have hu := tsupport_mul_subset_right (f := p.u) (g := l.q ∘ p.u) hy
      exact Inlet.positive_preimage p (hk (tsupport_comp_subset_preimage l.q p.smooth_u.continuous hu)) rfl
    exact level_ends dom p l hi
  | bracket l l' hd =>
    obtain ⟨V,hv,hs⟩ := level_ends dom p l hk.1.2.2.2.2
    obtain ⟨D,hd',hz⟩ := level_ends dom p l' hk.2.2.2.2.2
    refine ⟨V ∩ D,hv.inter hd',fun x hx hh => neg_eq_zero.mpr ?_⟩
    exact wall_bracket (s := l.lift dom p) (z := l'.lift dom p) dom (hv.op.inter hd'.op)
      (fun y hy hy' => hs y hy hy'.1) (fun y hy hy' => hz y hy hy'.2) hx hh

theorem all_probe_ends (dom : Domain Ω Γ) (p : Densities c) {Z : Set (ℝ → ℝ)}
    (F : Finset (Probe I)) (hk : ∀ k ∈ F, Probe.permitted p Z k) :
    ∃ V, Ends c V ∧ ∀ k ∈ F, ∀ x ∈ frontier Ω, x ∈ V → (stream dom p k).ψ x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨univ,⟨isOpen_univ,mem_univ _,mem_univ _⟩,by simp⟩
  | @insert k F _ ih =>
    obtain ⟨V,hv,hu⟩ := ih (fun j hj => hk j (Finset.mem_insert_of_mem hj))
    obtain ⟨D,hd,hh⟩ := probe_ends dom p k (hk k (Finset.mem_insert_self _ _))
    refine ⟨V ∩ D,hv.inter hd,?_⟩
    intro j hj x hx he
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hh _ hx he.2
    exact hu _ hj _ hx he.1

/-- A single height band suffices for every wave program, independent of
its length, frequencies, coefficients, and physical scale. -/
theorem all_wave_ends (q : Window B U u) (e : Persistent dom B F U)
    (a : Aligned f c θ) (b : CollarWave.Band f Ω E δ R) :
    ∃ V, Ends c V ∧ ∀ v : Action (q.wall e a) f Ω,
      ∀ x ∈ frontier Ω, x ∈ V → v.g.ψ x = 0 := by
  let K := Icc 0 c.L ∩ {y | B.low ≤ p.u y}
  have hc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const p.smooth_u.continuous)
  have hi : K ⊆ Ioo 0 c.L := fun _ hy =>
    Inlet.positive_preimage p (B.positive.trans_le hy.2) rfl
  refine ⟨_,ends_of_support c hc hi,?_⟩
  intro v x hx hn
  have hw := wave_weighted (a₀ := a) (B := B) (ho := isOpen_Ioo)
    (hi := q.sub.trans e.inside) b v
  apply neg_eq_zero.mp
  change (flipped v).ψ x = 0
  by_cases hs : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := hs
    have hu : p.u y ∉ q.levels := fun h => hn ⟨y,⟨Ioo_subset_Icc_self hy,
      (e.inside (q.sub h)).1.le⟩,rfl⟩
    refine (hw.2.1 y hy).trans ?_
    have hz : v.coeff (p.u y) = 0 := (level v).vanish hu
    simp only [Level.signal,level,hz,mul_zero]
  exact hw.2.2 x hx hs

end SingleControl.Signed
