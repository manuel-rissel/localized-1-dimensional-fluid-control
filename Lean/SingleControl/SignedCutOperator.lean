module
public import SingleControl.SignedTransport

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward maps and exact loss sets of the physical control -/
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


/-- The action list is in forward execution order. The probes are in
the backward order supplied by schedule. -/
def before_cut (dom : Domain Ω Γ) (p : Densities c)
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  forward_waves A ∘ advance dom p P

def transport (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (ℓ : ℝ)
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  m.flow.Φ ℓ ∘ before_cut dom p A P

def survivors (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (ℓ : ℝ)
    (A : List (Action w f Ω)) (P : List (Probe I × ℝ)) :=
  (before_cut dom p A P) ⁻¹' Cut.initial m.flow Ω ℓ

theorem initial_iff (m : Cut.OutwardLift p Y) (ℓ : ℝ) (x : Plane) :
    m.flow.Φ ℓ x ∈ Cut.finalSet m.flow Ω ℓ ↔ x ∈ Cut.initial m.flow Ω ℓ := by
  refine ⟨fun hx => ?_,Cut.forward m.flow⟩
  have h := Cut.backward m.flow hx
  rwa [← m.flow.add,neg_add_cancel,m.flow.identity] at h

theorem transport_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y)
    (he : eligible dom p Y P)
    (hp : path_clear dom p (waves A.reverse '' Cut.initial m.flow (closure Ω) ℓ) P) :
    ∃ v : Cut.Passage Ω, Transports v (transport dom m ℓ A P) (survivors dom m ℓ A P) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-ℓ) ℓ := by
  obtain ⟨v,hv,hv',hk⟩ := collar_kick hY b hcut hℓ hs he hp
  refine ⟨v,⟨(m.flow.spatial ℓ).continuous.comp
    ((forward_waves_continuous A).comp (advance_continuous dom p P)),?_,?_,?_,?_⟩,hk⟩
  · intro x
    rw [hv',transport,before_cut]
    simp only [Function.comp_apply,← m.flow.add,neg_add_cancel,m.flow.identity,
      waves_left,walk_advance]
  · intro x
    rw [hv',transport,before_cut]
    simp only [Function.comp_apply,advance_walk,waves_right,← m.flow.add,
      add_neg_cancel,m.flow.identity]
  · intro x
    rw [hv]
    exact initial_iff m ℓ _
  rw [hv]
  exact Cut.terminal_sub m.flow hℓ.le

theorem first_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y) :
    ∃ v : Cut.Passage Ω, Transports v (m.flow.Φ ℓ ∘ forward_waves A)
      ((forward_waves A) ⁻¹' Cut.initial m.flow Ω ℓ) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-ℓ) ℓ :=
  transport_kick (P := ([] : List (Probe ∅ × ℝ))) hY b hcut hℓ hs
    (by simp [eligible]) (by simp [path_clear])

theorem both_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ', ∃ y, Walk (-1) (inlet c)ᶜ A'.reverse x y)
    (he : eligible dom p Y P)
    (hp : path_clear dom p (waves A'.reverse '' Cut.initial m.flow (closure Ω) ℓ') P) :
    let F := m.flow.Φ ℓ ∘ forward_waves A
    ∃ v : Cut.Passage Ω, Transports v (transport dom m ℓ' A' P ∘ F)
      ((forward_waves A) ⁻¹' Cut.initial m.flow Ω ℓ ∩ F ⁻¹' survivors dom m ℓ' A' P) ∧
      Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-(ℓ+ℓ')) (ℓ+ℓ') := by
  obtain ⟨u,hu,hk⟩ := first_kick hY b hcut hℓ hs
  obtain ⟨v,hv,hk'⟩ := transport_kick hY b hcut hℓ' hs' he hp
  refine ⟨chain u v,hu.comp hv,?_⟩
  intro a d T η ε
  exact chain_kick hk hk'

end SingleControl.Signed
