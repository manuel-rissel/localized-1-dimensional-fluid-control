module
public import SingleControl.LastCutUniform

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform comparison for rough incoming vorticities -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable (g : Switched.Generator Z A)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2))


variable {C : ℝ} {Q : Set (Scalar Ω)}

/-- Compare the endpoint against free passive tests in the actual drift.
The last term bounds the contribution of the force. -/
def FollowsCut (Z : Plane → Plane) (L ν C δ : ℝ) (x y : Scalar Ω) (cost : ℝ) :=
  ∀ q : TestSpace Ω, ∃ u, Passive Z L ν C δ q u ∧ ‖y-u 1‖ ≤ ‖x-q.val‖ + cost

include hg in
theorem passive_compact (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (hν : 0 < ν) (he : 0 < ε) (hc : IsCompact Q)
    (hn : ∀ᶠ δ in 𝓝[>] 0, ∃ x y : Scalar Ω, ∃ d, FollowsCut Z L ν C δ x y d) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ w ∈ Q, ∀ x y : Scalar Ω, ∀ d, FollowsCut Z L ν C δ x y d →
      ‖y - (last g dom.isOpen L hL.le).operator dom.isOpen w‖ < ‖x-w‖ + d + ε := by
  let U (v : TestSpace Ω) := Metric.ball v.val (ε/3)
  have hε : 0 < ε/3 := by positivity
  have hcov : Q ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨v,hv⟩ := (testSpace_dense dom.isOpen).exists_dist_lt x hε
    exact mem_iUnion.mpr ⟨v,hv⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  let p := last g dom.isOpen L hL.le
  let k := p.operator dom.isOpen
  have hu : ∀ᶠ δ in 𝓝[>] 0, ∀ q ∈ s, ∀ u, Passive Z L ν C δ q u →
      ‖u 1 - k q.val‖ < ε/3 := by
    apply (eventually_all_finset s).mpr
    intro q _
    apply passive_uniform g hg dom hZ hL q hν hε
    filter_upwards [hn] with δ hδ
    obtain ⟨_,_,_,h⟩ := hδ
    obtain ⟨u,hu,_⟩ := h q
    exact ⟨u,hu⟩
  filter_upwards [hu] with δ hδ
  intro w hw x y d h
  obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp (hs hw)
  change dist w q.val < ε/3 at hq'
  rw [dist_eq_norm] at hq'
  obtain ⟨u,hu,herr⟩ := h q
  have hk : ‖k q.val - k w‖ ≤ ‖w-q.val‖ := by
    rw [norm_sub_rev,← map_sub]
    exact p.norm_act dom.isOpen _
  refine (norm_sub_le_norm_sub_add_norm_sub y (u 1) (k w)).trans_lt
    ((add_le_add herr (norm_sub_le_norm_sub_add_norm_sub (u 1) (k q.val) (k w))).trans_lt ?_)
  linarith only [hk,hδ q hq u hu,hq',norm_sub_le_norm_sub_add_norm_sub x w q.val]

end SingleControl.Cut
