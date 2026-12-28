module

public import SingleControl.PulseDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kinetic energy jump with nonidentity motion

The weak displacement estimate against Dirichlet tests passes to the
gradient of the Dirichlet inverse. Combining this with the packet cross
term gives a bound valid before adding up the jumps.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {h L δ C B ρ : ℝ} {A E Ω Γ S D : Set Plane} {F : Plane → Plane}
  {z w p : Scalar Ω} {f : Frame L}

lemma dual_to_velocity (dom : Domain Ω Γ) {v : Scalar Ω}
    (hc : 0 ≤ C) (he : ∀ q : TestSpace Ω, |⟪q.val,v⟫_ℝ| ≤ C*‖testGrad Ω q‖) :
    ‖recover dom v‖ ≤ C := by
  obtain ⟨G,hg,hu⟩ := potential_weak dom v
  obtain ⟨q,hq,ht⟩ := hg.graph
  have hh := le_of_tendsto_of_tendsto'
    (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))).abs
    (ht.norm.const_mul C) (fun n => he (q n))
  have hp : ‖recover dom v‖^2 = ‖G‖^2 := by
    rw [hu,← real_inner_self_eq_norm_sq,turnField_inner,real_inner_self_eq_norm_sq]
  have ha := hg.graph.energy_test hg
  rw [real_inner_self_eq_norm_sq] at ha
  rw [← abs_neg,← ha,abs_of_nonneg (sq_nonneg _)] at hh
  have hb : ‖G‖ ≤ C := by nlinarith [norm_nonneg G]
  exact (sq_le_sq₀ (norm_nonneg _) hc).mp
    (hp.trans_le (pow_le_pow_left₀ (norm_nonneg _) hb _))

theorem velocity_displacement (T : Tube f A E δ) (dom : Domain (interior A) Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S D F,
      Step (interior A) S D F h → Thin (interior A) S h →
      ∀ z w : Scalar (interior A), Moves S D F z w →
      ‖recover dom (w-z)‖ ≤ C*h*‖z‖ := by
  obtain ⟨C,hC,he⟩ := test_displacement T
  refine ⟨√C,sqrt_nonneg _,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh h₀
  change 0 < h at h₀
  intro S D F step hs z w hm
  refine dual_to_velocity dom (by positivity) (fun q => ?_)
  rw [mul_right_comm (√C*h) ‖z‖]
  exact step.dual_estimate hm h₀ hC (hh S D F step hs) q

lemma Step.jump {dom : Domain Ω Γ} (step : Step Ω S D F h)
    (hm : Moves S D F z w) (hp : PhysicalBounds dom ρ B p)
    (he : ‖recover dom (w-z)‖ ≤ C*h*‖z‖) :
    ‖recover dom (w+p)‖^2 - ‖recover dom z‖^2 ≤
      2*C*h*‖z‖*‖recover dom z‖ + (C*h*‖z‖)^2 +
      B*ρ*(2*√(volume.real Ω)*‖z‖+1) := by
  have h₀ := hp.pos
  have hB := hp.nn
  have h₁ : ‖recover dom w‖ ≤ C*h*‖z‖+‖recover dom z‖ := by
    rw [map_sub] at he
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₃ := (le_abs_self _).trans (hp.jump w)
  rw [add_comm p w] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (step.contraction hm)
    (show 0 ≤ B*ρ*2*√(volume.real Ω) by positivity)
  linarith

theorem kinetic_jump (T : Tube f A E δ) (dom : Domain (interior A) Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S D F,
      Step (interior A) S D F h → Thin (interior A) S h →
      ∀ z w : Scalar (interior A), Moves S D F z w →
      ∀ ρ B : ℝ, ∀ p : Scalar (interior A), PhysicalBounds dom ρ B p →
      ‖recover dom (w+p)‖^2 - ‖recover dom z‖^2 ≤
        2*C*h*‖z‖*‖recover dom z‖ + (C*h*‖z‖)^2 +
        B*ρ*(2*√(volume.real (interior A))*‖z‖+1) := by
  obtain ⟨C,hC,h⟩ := velocity_displacement T dom
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with h hh
  intro S D F step hs z w hm ρ B p hp
  exact step.jump hm hp (hh S D F step hs z w hm)

end SingleControl.Pulse.Cartesian.Motion
