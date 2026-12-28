module
public import SingleControl.SignedRobust

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packet parameters and the physical one-cut and two-cut impulses -/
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


variable {F : Finset (Probe I)} {i : Inlet.Fibre p t} {v₀ : ℝ}
    {D₀ : Set ℝ} {a₁ : Persistent dom B F D₀}

/-- A physical impulse agrees in duality with the forward map on the
surviving initial particles. Its operator norm is at most one. -/
def Impulse (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω)
    (D : Set Plane) (G : Plane → Plane) (ℓ : ℝ) : Prop :=
  ∃ Q : Scalar Ω →L[ℝ] Scalar Ω, ‖Q‖ ≤ 1 ∧ Mesh.Kick dom c Y p.u Q (-ℓ) ℓ ∧
    ∀ z : Scalar Ω, ∀ g : Plane → ℝ,
      (∫ x in Ω, Q z x * g x) = ∫ x in D, z x * g (G x)

theorem Transports.impulse {G : Plane → Plane}
    (h : Transports v G D) (hk : Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-ℓ) ℓ) :
    Impulse dom p Y D G ℓ :=
  ⟨v.operator dom.isOpen,v.op_norm dom.isOpen,hk,h.pair dom.isOpen⟩

theorem one_impulse (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A.reverse x y) :
    Impulse dom p Y (forward_waves A ⁻¹' Cut.initial m.flow Ω ℓ)
      (m.flow.Φ ℓ ∘ forward_waves A) ℓ := by
  obtain ⟨_,hu,hk⟩ := first_kick hY b hcut hℓ hs
  exact hu.impulse hk

/-- The first cut uses time αH and the second uses H. Probe times are
H times the positive coefficients chosen in the scaled separation model. -/
theorem two_impulse (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) {H α d r N m₀ : ℝ} (hH : 0 < H)
    {K₀ : Set ℝ} {q : Window B D₀ v₀} {β : ↥F → ℝ}
    (hr : (q.data a₁ i).Ready K₀ α β d r N m₀)
    (hp : ∀ k ∈ F, Probe.permitted p (traces dom p Y) k)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) (α*H), ∃ y,
      Walk (-1) (inlet c)ᶜ A.reverse x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) H, ∃ y,
      Walk (-1) (inlet c)ᶜ A'.reverse x y)
    (hc : path_clear dom p (waves A'.reverse '' Cut.initial m.flow (closure Ω) H)
      (schedule F β H)) :
    let G := m.flow.Φ (α*H) ∘ forward_waves A
    let P := schedule F β H
    Impulse dom p Y ((forward_waves A) ⁻¹' Cut.initial m.flow Ω (α*H) ∩
      G ⁻¹' survivors dom m H A' P) (transport dom m H A' P ∘ G) (α*H + H) := by
  obtain ⟨_,ht,hk⟩ := both_kick hY b hcut (mul_pos hr.ap hH) hH hs hs'
    (schedule_ready a₁ q hr hp hH.le) hc
  exact ht.impulse hk

end SingleControl.Signed
