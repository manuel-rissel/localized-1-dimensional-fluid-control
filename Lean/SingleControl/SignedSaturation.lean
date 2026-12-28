module
public import SingleControl.SignedCopies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to availability of literal translated copies -/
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


open SingleControl.Separate SingleControl.Inlet
variable {I : Set ℝ} {B : Band p t} {i : Fibre p t} {L : Finset (Probe I)}
  {a₀ b₀ v₀ : ℝ}

theorem Stable.support (h : Stable dom B L i v₀ a₀ b₀)
    (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) :
    tsupport (copies dom B L i v₀ φ) ⊆ p.u ⁻¹' (p.u '' tsupport φ) := by
  apply closure_minimal _ ((hc.image p.smooth_u.continuous).isClosed.preimage p.smooth_u.continuous)
  intro y hy
  by_contra hn
  refine hy (Finset.sum_eq_zero fun j hj => ?_)
  by_contra he
  refine hn ⟨_,subset_tsupport _ he,?_⟩
  obtain ⟨w,hw,hw'⟩ := hp (subset_tsupport _ he)
  rw [← hw',B.right _ (h.inside hw)]
  rw [h.offset hj hw] at hw'
  have hy' := add_right_cancel hw'
  exact (B.right w (h.inside hw) j).symm.trans (congrArg p.u hy')

theorem Stable.compact_inlet (h : Stable dom B L i v₀ a₀ b₀)
    (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ B.a i '' Ioo a₀ b₀) :
    tsupport (copies dom B L i v₀ φ) ⊆ Ioo 0 c.L := by
  intro y hy
  obtain ⟨x,hx,he⟩ := h.support hc hp hy
  obtain ⟨u,hu,rfl⟩ := hp hx
  exact positive_preimage p (B.positive.trans (h.inside hu).1)
    (he.symm.trans (B.right u (h.inside hu) i))

/-- The scalar packet target. In the standard inlet specialization
all weights are nonzero and the copies have positive orientation. -/
def CopiesAvailable (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (B : Band p t) : Prop :=
  ∀ (I : Set ℝ) (L : Finset (Probe I)),
    (∀ k ∈ L, Probe.permitted p (traces dom p Y) k) →
    ∀ l r, l < r → Ioo l r ⊆ Ioo B.low B.high →
    (∀ i j, EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ u ∈ Ioo l r, B.W i u ≠ B.W j u) →
    (∀ i j, ∀ u ∈ Ioo l r, ∀ w ∈ Ioo l r,
      B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u ↔
      B.Tied i j (Separate.Y dom p) (Separate.V dom p) L w) →
    ∀ v ∈ Ioo l r, ∀ i, ∃ a b, v ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B.a i '' Ioo a b → Available dom c Y p.u (copies dom B L i v φ)

theorem CopiesAvailable.packets (h : CopiesAvailable dom p Y B) : Packets dom p Y B := by
  intro I L hp l r hl hi hw ht v hv i
  obtain ⟨a,b,ha,hb,hp'⟩ := h I L hp l r hl hi hw ht v hv i
  have hs : Stable dom B L i v a b :=
    ⟨hb.trans hi,ha,fun j u hu => ht i j v hv u (hb hu)⟩
  refine ⟨a,b,ha,hb,?_⟩
  intro ψ hψ hc hsup
  exact ⟨copies dom B L i v ψ,hs.trace hψ hsup,hp' ψ hψ hc hsup,
    fun _ => hs.off hsup,fun j _ hu => hs.values hsup j hu⟩

theorem boundary_of_copies
    (h : ∀ Ω Γ : Set Plane, ∀ dom : Domain Ω Γ, ∀ c : Arcs Ω Γ, ∀ p : Densities c,
      ∀ Y : H Ω, ProfileLift p Y → ∀ t : ℝ, ∀ B : Band p t, CopiesAvailable dom p Y B) :
    Wall.BoundaryStatement :=
  boundary_of_packets (fun Ω Γ dom c p Y hY t B => (h Ω Γ dom c p Y hY t B).packets)

end SingleControl.Signed
