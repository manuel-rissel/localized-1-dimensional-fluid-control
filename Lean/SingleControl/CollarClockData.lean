module

public import SingleControl.CollarClockLimit
public import SingleControl.ClockTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform data bounds and simultaneous fineness of the clock
-/

@[expose] public noncomputable section
namespace SingleControl.Clock
open MeasureTheory Pulse Cone.Rough
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000


variable {T a b h ρ R d M : ℝ} {n : ℕ}
  {σ : Fin n → Pulse.Slot} {f : ℝ → ℝ} {I : Set ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ}
  {U : K → Lp ℝ 2 (time T)}

open Planar.ArcControl
variable {Ω : Set Plane} {L : Type} [TopologicalSpace L] {η C : ℝ}

theorem data_bounds [CompactSpace L] (X : C(L,Solenoidal Ω)) (F : C(L,Reset.Drive Ω T)) :
    ∃ M ≥ 0, ∀ k, ‖(X k).val‖ ≤ M ∧ ‖F k‖ ≤ M ∧
      (∫ t in Icc 0 T, ‖(F k) t‖^2) ≤ M := by
  have hs : Continuous (fun k => ‖(X k).val‖ + ‖F k‖ + ‖F k‖^2) :=
    ((continuous_subtype_val.comp X.continuous).norm.add F.continuous.norm).add
      (F.continuous.norm.pow 2)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨|M|,abs_nonneg _,fun k => ?_⟩
  have he : ‖(X k).val‖ + ‖F k‖ + ‖F k‖^2 ≤ |M| :=
    (le_abs_self _).trans ((hM _ (mem_univ k)).trans (le_abs_self _))
  rw [← Lp.norm_sq_eq_integral_norm_sq (F k)]
  have hx := norm_nonneg (X k).val
  have hf := norm_nonneg (F k)
  have hv := sq_nonneg ‖F k‖
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem coefficient_small (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, C*h < 1 := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (hh.const_mul C).eventually (gt_mem_nhds (by simp))

theorem fine_clock (_hR : 0 < R) (hd : 2*d < η/2) (M C a b : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ 16*(R*h)^2 < h ∧ C*h ≤ 1 ∧
      ∀ n : ℕ, (n:ℝ)*h = b-a → (n:ℝ)*(4*(R*h)^2)*M ≤ 1 ∧
        2*(d + (n:ℝ)*(4*(R*h)^2)*M) < η/2 := by
  let P := (b-a)*4*R^2*M
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hf : Tendsto (fun h : ℝ => 2*(d + P*h)) (𝓝[>] 0) (𝓝 (2*d)) := by
    simpa only [mul_zero,add_zero] using ((hh.const_mul P).const_add d).const_mul 2
  filter_upwards [self_mem_nhdsWithin,coefficient_small (16*R^2),coefficient_small C,
    coefficient_small P,hf.eventually (gt_mem_nhds hd)] with h hp hs hc hm he
  have hh' : 0 < h := hp
  refine ⟨hh',?_,hc.le,fun n hw => ?_⟩
  · convert mul_lt_mul_of_pos_right hs hh' using 1 <;> ring
  rw [show (n:ℝ)*(4*(R*h)^2)*M = P*h by unfold P; rw [← hw]; ring]
  exact ⟨hm.le,he⟩

end SingleControl.Clock
