module
public import SingleControl.LayerFar
public import SingleControl.LayerPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The smooth incoming profile and its first normal moment -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {a d : Plane → ℝ} {β : ℝ → ℝ}

def front (a d : Plane → ℝ) (β : ℝ → ℝ) (p σ : ℝ) (x : Plane) :=
  a x * ‖gradient d x‖ ^ 2 * β (phase d p σ x)

theorem front_smooth (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hb : ContDiff ℝ ∞ β) (p σ : ℝ) : ContDiff ℝ ∞ (front a d β p σ) := by
  exact (ha.mul ((smooth_gradient hd).norm_sq (𝕜 := ℝ))).mul (hb.comp (phase_smooth hd p σ))

theorem primitive_bound (hb : Continuous β) (hz : ∀ t ≤ 0, β t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ 1, |primitive β t| ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (primitive_cont hb).continuousOn
  refine ⟨|M|,abs_nonneg _,fun t ht => ?_⟩
  rcases le_total t 0 with h|h
  · rw [primitive_left hz _ h,abs_zero]
    exact abs_nonneg _
  simpa [Real.norm_eq_abs] using (hM t ⟨h,ht⟩).trans (le_abs_self _)

theorem front_error (dom : Domain Ω Γ) (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d)
    (hi : ∀ x ∈ Ω, 0 ≤ d x) (hb : ContDiff ℝ ∞ β) (hz : ∀ t ≤ 0, β t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ 1, ∀ σ ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ω,
      |front a d β p σ x - planarLap (corrector a d (twice β) p σ) x| ≤ C * σ := by
  obtain ⟨M,hM,hm⟩ := primitive_bound hb.continuous hz
  obtain ⟨N,hN,hn⟩ := primitive_bound (primitive_cont hb.continuous) (primitive_left hz)
  obtain ⟨U,hu⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (cross_continuous ha hd).continuousOn
  obtain ⟨V,hv⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (lap_continuous ha).continuousOn
  refine ⟨M * |U| + N * |V|,by positivity,?_⟩
  intro p hp σ hσ x hx
  have h₀ := hσ.1
  have ht : phase d p σ x ≤ 1 :=
    (sub_le_self _ (mul_nonneg (hi x hx) (by positivity))).trans hp
  have hu' : |cross a d x| ≤ |U| := (hu _ (subset_closure hx)).trans (le_abs_self _)
  have hv' : |planarLap a x| ≤ |V| := (hv _ (subset_closure hx)).trans (le_abs_self _)
  rw [twice,corrector_lap ha hd (primitive_deriv (primitive_cont hb.continuous))
    (primitive_deriv hb.continuous) p h₀.ne',front,← sub_sub,sub_sub_cancel]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos h₀]
  have h₂ : σ ^ 2 ≤ σ := pow_le_of_le_one h₀.le hσ.2 (by decide)
  exact (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (hm _ ht) h₀.le) hu' (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul h₂ (hn _ ht) (abs_nonneg _) h₀.le) hv' (abs_nonneg _)
      (by positivity))).trans_eq (by ring)

end SingleControl.Reversal
