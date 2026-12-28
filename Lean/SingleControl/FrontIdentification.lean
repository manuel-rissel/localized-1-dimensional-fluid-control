module
public import SingleControl.FrontVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the harmonic field for a continuous front -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane} {a d g : Plane → ℝ}
local notation "μ" => volume.restrict Ω

private theorem small_linear (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, R*s < ε := by
  have h : Tendsto (fun s : ℝ => R*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul R
  exact h.eventually (gt_mem_nhds he)

theorem front_identification (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d g : Plane → ℝ,
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ d → ContDiff ℝ ∞ g →
      (∀ x ∈ Ω, 0 ≤ d x) → (∀ y ∈ frontier Ω, d y = 0) →
      EqOn g a (frontier Ω) → (∀ x ∈ Ω, planarLap g x = 0) →
      ∀ k > 0, ∀ ε > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, Confined Ω A a d σ (k*σ) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ B ≥ 0, ∀ z : Scalar Ω,
        (∀ᵐ x ∂μ, |z x - front a d profile (P s) σ x| ≤ B) →
        (∀ᵐ x ∂μ, k*σ < infDist x A → |z x| ≤ σ^3) →
        ∀ᵐ x ∂μ, δ ≤ infDist x A →
          dist (curlVelocity dom z x) ((-(σ^2 * moment s)) • turn (gradient g x)) ≤
            σ^2 * (C * k^2 * B + ε) := by
  obtain ⟨C,hC,hc⟩ := front_velocity dom hA hne hδ
  refine ⟨C,hC,?_⟩
  intro a d g ha hd hg hi hw he hl k hk ε hε
  obtain ⟨M,hm⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (ha.continuous.mul ((continuous_gradient hd).norm.pow 2)).continuousOn
  obtain ⟨N,hn⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hg).continuousOn
  obtain ⟨θ,hθ,hsmall⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (small_linear (C * k^2 * |M| + |N|) (half_pos hε))).exists
  have hθ' : 0 < θ := hθ
  obtain ⟨β,hβ,hz,hpr,hmo⟩ := smooth_profile hθ'
  obtain ⟨L,hL,hb⟩ := hc a d g ha hd hg hi hw he hl β hβ hz
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small_linear k (by positivity : 0 < δ/8),
    small_linear (C * (k^2*L + 1)) (half_pos hε)] with σ hσ hq hsmall'
  intro hcon s hs B hB z herr ht
  have h₀ := hσ.1
  have h := hb k σ (B + |M| * θ) hk (Ioo_subset_Ioc_self hσ) hq (by positivity)
    hcon (P s) (forward ⟨s,hs⟩).property.2 z (by
      filter_upwards [herr,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
      refine (abs_sub_le _ (front a d profile (P s) σ x) _).trans (add_le_add hx ?_)
      rw [front,front,← mul_sub,abs_mul,abs_sub_comm]
      exact mul_le_mul ((hm x (subset_closure hx')).trans (le_abs_self _))
        (hpr _) (abs_nonneg _) (abs_nonneg _)) ht
  filter_upwards [h,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
  intro hy
  refine (dist_triangle _ _ _).trans ((add_le_add (hx hy) (show _ ≤ σ^2 * θ * |N| from ?_)).trans ?_)
  · rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,neg_sub_neg,abs_sub_comm,← mul_sub,
      abs_mul,abs_pow,sq_abs,Arc.turn_norm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hmo s hs) (sq_nonneg _))
      ((hn _ (subset_closure hx')).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add hsmall.le hsmall'.le) (sq_nonneg σ)]

end SingleControl.Reversal
