module
public import SingleControl.LayerFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quantitative velocity estimate from the front and tail errors -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ A : Set Plane} {a d g : Plane → ℝ}
local notation "μ" => volume.restrict Ω

theorem front_velocity (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d g : Plane → ℝ,
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ d → ContDiff ℝ ∞ g →
      (∀ x ∈ Ω, 0 ≤ d x) → (∀ y ∈ frontier Ω, d y = 0) →
      EqOn g a (frontier Ω) → (∀ x ∈ Ω, planarLap g x = 0) →
      ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t ≤ 0, β t = 0) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ k σ B : ℝ, 0 < k → σ ∈ Ioc (0:ℝ) 1 → k*σ < δ/8 →
        0 ≤ B → Confined Ω A a d σ (k*σ) →
        ∀ p ≤ 1, ∀ z : Scalar Ω, (∀ᵐ x ∂μ, |z x - front a d β p σ x| ≤ B) →
        (∀ᵐ x ∂μ, k*σ < infDist x A → |z x| ≤ σ^3) →
        ∀ᵐ x ∂μ, δ ≤ infDist x A →
          dist (curlVelocity dom z x) ((-(σ^2 * twice β p)) • turn (gradient g x)) ≤
            σ^2 * (C * (k^2 * (B + L*σ) + σ)) := by
  obtain ⟨C,hC,hc⟩ := layer_estimate dom hA hne hδ
  refine ⟨C,hC,?_⟩
  intro a d g ha hd hg hi hw he hl β hβ hz
  obtain ⟨L,hL,hb⟩ := front_error dom ha hd hi hβ hz
  refine ⟨L,hL,?_⟩
  intro k σ B hk hσ hq hB hcon p hp z herr ht
  have h₀ := hσ.1
  have h := hc (k*σ) (B + L*σ) (σ^3) (by positivity) hq (by positivity) (by positivity)
    a d g (twice β) p σ z ha hd hg (primitive_smooth (primitive_smooth hβ))
    hw he hl (primitive_left (primitive_left hz)) hp h₀ hcon
    (by
      filter_upwards [herr,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
      exact (abs_sub_le _ (front a d β p σ x) _).trans (add_le_add hx (hb p hp σ hσ x hx'))) ht
  filter_upwards [h] with x hx
  exact fun hx' => (hx hx').trans_eq (by ring)

end SingleControl.Reversal
