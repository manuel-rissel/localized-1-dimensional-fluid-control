module
public import SingleControl.ResetCouplingInject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a weak initial increment to strong continuity on a compact family -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {B : Scalar Ω →L[ℝ] H Ω} {Q : Set (Scalar Ω)}

theorem close_to_test (he : 0 < ε) (hB : Poisson B)
    (u : TestSpace Ω) (hu : ‖q-u.val‖ < ε/4)
    (hx : ‖x‖^2 ≤ ‖q‖^2 + ε^2/8)
    (hv : ‖testGrad Ω u‖ * ‖B (x-q)‖ ≤ ε^2/8) : ‖x-q‖ < ε := by
  obtain ⟨_,hp⟩ := hB (x-q)
  have h₁ := (real_inner_le_norm (testGrad Ω u) (B (x-q))).trans hv
  rw [hp.equation u] at h₁
  have h₂ := (neg_le_abs _).trans (abs_real_inner_le_norm (q-u.val) (x-q))
  rw [inner_sub_left] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hu.le (norm_nonneg (x-q))
  have h₄ : ‖x-q‖^2 = ‖x‖^2 - ‖q‖^2 - 2 * ⟪q,x-q⟫_ℝ := by
    rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm]
    ring
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  nlinarith only [h₁,h₂,h₃,h₄,hx,sq_nonneg (‖x-q‖-ε/2),sq_pos_of_pos he]

theorem compact_increment (dom : Domain Ω Γ) (hB : Poisson B)
    (hc : IsCompact Q) (he : 0 < ε) :
    ∃ θ > 0, ∀ q ∈ Q, ∀ x : Scalar Ω, ‖x‖^2 ≤ ‖q‖^2 + ε^2/8 →
      ‖B (x-q)‖ ≤ θ → ‖x-q‖ < ε := by
  let U (v : TestSpace Ω) := Metric.ball v.val (ε/4)
  have hcov : Q ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨v,hv⟩ := (testSpace_dense dom.isOpen).exists_dist_lt x (by positivity : 0 < ε/4)
    exact mem_iUnion.mpr ⟨v,hv⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ s, ‖testGrad Ω v‖ * t < ε^2/8 :=
    (eventually_all_finset s).mpr fun v _ =>
      (hi.const_mul _).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  obtain ⟨θ,hθ,hθ'⟩ := (ht.and (eventually_mem_nhdsWithin)).exists
  refine ⟨θ,hθ',?_⟩
  intro q hq x hx hx'
  obtain ⟨v,hv,hq'⟩ := mem_iUnion₂.mp (hs hq)
  change dist q v.val < ε/4 at hq'
  rw [dist_eq_norm] at hq'
  exact close_to_test he hB v hq' hx
    ((mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans (hθ v hv).le)

end SingleControl.Injection
