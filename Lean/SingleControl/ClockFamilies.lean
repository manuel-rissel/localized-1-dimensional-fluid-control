module
public import SingleControl.ClockJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform bounds and continuous scalar coefficients -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

theorem scale_family {d : K → ℝ} (hd : Continuous d) (hf : ContDiff ℝ ∞ f) :
    SmoothFamily (fun k => d k • f) := by
  refine ⟨fun k => hf.const_smul (d k),fun n => ?_⟩
  apply ((hd.comp continuous_fst).smul ((hf.continuous_iteratedDeriv n (by simp)).comp
    (continuous_snd (X := K)))).congr
  intro u
  exact (iteratedDeriv_const_smul (n := n) ((hf.of_le (by simp)).contDiffAt) (d u.1)).symm

theorem fixed_family (K : Type) [TopologicalSpace K] (hf : ContDiff ℝ ∞ f) :
    SmoothFamily (fun _ : K => f) :=
  ⟨fun _ => hf,fun n => (hf.continuous_iteratedDeriv n (by simp)).comp continuous_snd⟩

theorem SmoothFamily.uniform [CompactSpace K] (ha : SmoothFamily A) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k t, t ∈ Icc 0 T → |A k t| ≤ M ∧ |deriv (A k) t| ≤ M := by
  have hd : Continuous (fun u : K × ℝ => deriv (A u.1) u.2) := by
    simpa only [iteratedDeriv_one] using ha.2 1
  have hc : IsCompact ((univ : Set K) ×ˢ Icc 0 T) := isCompact_univ.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn ha.eval.continuousOn
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 (max M N),le_max_left _ _,fun k t ht => ?_⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(hM (k,t) ⟨mem_univ _,ht⟩).trans (le_max_of_le_right (le_max_left _ _)),
    (hN (k,t) ⟨mem_univ _,ht⟩).trans (le_max_of_le_right (le_max_right _ _))⟩

end SingleControl.Clock
