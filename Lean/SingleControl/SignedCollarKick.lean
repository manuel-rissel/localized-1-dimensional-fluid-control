module
public import SingleControl.SignedChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Collar moves, positive probes and one or two exact negative cuts -/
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


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}
  {A A' : List (Action (a₀.standard B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


/-- The list of probes acts before the list of waves in physical time.
Both lists are supplied in backward test order. -/
theorem collar_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y)
    (he : eligible dom p Y P)
    (hp : path_clear dom p (waves A '' Cut.initial m.flow (closure Ω) ℓ) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ ∧
      v.back = (walk dom p P ∘ waves A) ∘ m.flow.Φ (-ℓ) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-ℓ) ℓ := by
  have hc := Cut.compact m.flow dom.bounded hℓ.le
  obtain ⟨hw,hw'⟩ := collar_move (dom := dom) hY b hc (Cut.initial_sub m.flow hℓ.le) hs
  have h := walk_after hY hw hc hw' he hp
  let l := Cut.last m.flow dom.isOpen ℓ hℓ.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) ℓ) :=
    fun _ hx => (Cut.accepted m.flow hℓ.le hx).1
  refine ⟨h.passage l hm,rfl,rfl,?_⟩
  intro a d T η ε
  exact h.kick hY hcut hℓ

theorem wave_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ ∧
      v.back = waves A ∘ m.flow.Φ (-ℓ) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-ℓ) ℓ := by
  exact collar_kick (P := ([] : List (Probe ∅ × ℝ))) hY b hcut hℓ hs
    (by simp [eligible]) (by simp [path_clear])

theorem two_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ', ∃ y, Walk (-1) (inlet c)ᶜ A' x y)
    (he : eligible dom p Y P)
    (hp : path_clear dom p (waves A' '' Cut.initial m.flow (closure Ω) ℓ') P) :
    let step₁ := waves A ∘ m.flow.Φ (-ℓ)
    let step₂ := (walk dom p P ∘ waves A') ∘ m.flow.Φ (-ℓ')
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ' ∩ step₂ ⁻¹' Cut.finalSet m.flow Ω ℓ ∧
      v.back = step₁ ∘ step₂ ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-(ℓ+ℓ')) (ℓ+ℓ') := by
  obtain ⟨u,hu,hu',hku⟩ := wave_kick hY b hcut hℓ hs
  obtain ⟨v,hv,hv',hkv⟩ := collar_kick hY b hcut hℓ' hs' he hp
  refine ⟨chain u v,by simp only [chain,hu,hv,hv'],by simp only [chain,hu',hv'],?_⟩
  intro a d T η ε
  exact chain_kick hku hkv

end SingleControl.Signed
