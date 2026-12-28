module
public import SingleControl.SignedOutsideData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outside-band clearance for the physical signed lists -/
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


/-- The same coefficient bound r works for every word, every positive
cut factor and every probe list from the given finite family. -/
theorem outside (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hc : Cut.Clears m) (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h),
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        ∀ (P : Coeff I), (∀ l ∈ P, l.1 ∈ F) → ∀ T > 0, CollarWave.travel dom p P * T ≤ r*A →
          CollarWave.traces dom p h (inlet c)ᶜ (times T P) y := by
  filter_upwards [o.near b hA hρ hs hw,off_band o.middle hA q e a b hρ hs hw,eventually_small]
    with h he hm hh
  intro x hx hi
  by_cases hn : x ∈ o.N
  · exact he x hx (hc _ (mul_pos hA hh.1) hx) hn hi
  obtain ⟨y,h₁,h₂,h₃⟩ := hm x hx hn hi
  exact ⟨y,h₁,h₂,fun P _ => h₃ P⟩

theorem outside_list (o : OutsideData m q e a r) (b : CollarWave.Band f Ω E δ R)
    (hc : Cut.Clears m) (hA : 0 < A) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (hw : Covers W H₀)
    (P : Coeff I) (hp : ∀ l ∈ P, l.1 ∈ F) (hT : 0 < T)
    (ht : CollarWave.travel dom p P * T ≤ r*A) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h),
      ¬ Incident B H₀ ρ x →
      ∃ y, Walk (-1) (inlet c)ᶜ (W.map (q.run e a b h)).reverse x y ∧ dist y x ≤ h ∧
        CollarWave.traces dom p h (inlet c)ᶜ (times T P) y := by
  filter_upwards [outside o b hc hA hρ hs hw] with _ hu
  intro x hx hi
  obtain ⟨y,h₁,h₂,h₃⟩ := hu x hx hi
  exact ⟨y,h₁,h₂,h₃ P hp T hT ht⟩

end SingleControl.Signed
