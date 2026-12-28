module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Steadiness
public import Planar.InteriorProof.SeedDisks
public import FlowAnalysis.PuncturedTorus
public import FlowAnalysis.ControlRegionGeometry
public import ControlFoundations.ActuatorChart

/-! # The physical chart for (2.1) on the torus -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set LocalizedBoundary.Spatial FlowAnalysis
open Planar.Interior.Shifts (disk disk_open)
open LocalTorusForcing (toTorus)
open Periodization (shift shift_index_zero_of_norm_lt)
open PeriodicVortices (periodizeVector)
open TranslatedInteractions (translate periodizeVector_translate)
open ControlFoundations.Registry (period period_pos)
set_option maxHeartbeats 1300000
variable {a : ℝ} {x z : Plane}

private theorem chart_norm (ha : 0 < a) (hx : x ∈ disk z (3*a)) : ‖x-z‖ ≤ 3*a := by
  have h : (x-z).1^2 + (x-z).2^2 < (3*a)^2 := hx
  rw [norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).2]) (by positivity),
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (x-z).1]) (by positivity)⟩

/-- The chart on which the two-disk criterion acts is injective for every
admissible localized scale used by the physical torus construction. -/
theorem cell_chart (z : Plane) (ha : 0 < a) (hs : 10*a < 1) :
    IsOpen (disk z (3*a)) ∧ InjOn toTorus (disk z (3*a)) ∧
    toTorus '' disk z (3*a) ⊆ ControlRegionGeometry.localizationSet z a := by
  refine ⟨disk_open _ _,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨n,hn⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles x y).mp he
    have hd : ‖x-y‖ < 1 := by
      have h := norm_sub_le (x-z) (y-z)
      rw [sub_sub_sub_cancel_right] at h
      linarith [chart_norm ha hx,chart_norm ha hy]
    have h₀ : n = 0 := shift_index_zero_of_norm_lt zero_lt_one n (by
      rw [← hn,add_sub_cancel_left] at hd
      exact hd)
    simpa only [h₀,show shift 1 0 = 0 by simp [shift],add_zero] using hn.symm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith [chart_norm ha hx]

/-- No lattice copy changes the formula anywhere on the physical disk,
including the transition annuli. -/
theorem cell_chart_formula (ha : 0 < a) (hs : 10*a < 1) (hx : x ∈ disk z (3*a)) :
    period • periodizeVector 1 (translate z (cell a)) x =
      Profile.raw (period*a) (period • z) (period • x) := by
  rw [← cell_physical ha z x,periodizeVector_translate]
  apply congrArg (period • ·)
  apply ControlFoundations.ActuatorFormula.copy_eq (by linarith : a < 1/10) _ (chart_norm ha hx)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hp := period_pos
  have hne : Profile.W (period*a) (period • (0:Plane)) (period • y) ≠ 0 := by
    rw [Profile.W,Function.comp_apply,← cell_physical ha 0 y,translate,sub_zero]
    exact fun hh => (smul_ne_zero hp.ne' hy)
      (vectorEquiv.injective (hh.trans (map_zero vectorEquiv).symm))
  have hb := Profile.box_bound (mul_pos hp ha) _ (subset_tsupport _ hne)
  rw [Metric.mem_closedBall,smul_zero,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hp] at hb
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_mul_le_mul_left (by nlinarith : period * ‖y‖ ≤ period * (3*a)) hp

end Planar.Dependency
