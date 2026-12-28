module
public import SingleControl.QuadrupoleTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Positive outward velocity on the vertical radius -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

open Planar

theorem vertical_inside {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : (0,r) ∈ Chart.disk := by
  rw [Chart.circle_mem,Chart.circle]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
  nlinarith [hr.1,hr.2]

theorem vertical_wall : ((0,0.54) : Plane) ∈ frontier D := by
  let e := Complex.equivRealProdCLM.symm
  have hd : D = e ⁻¹' Metric.ball (0:ℂ) 0.54 := by
    rw [D,Shifts.disk_eq,map_zero,abs_of_pos (by norm_num : (0:ℝ)<0.54)]
  have he : frontier D = e ⁻¹' Metric.sphere (0:ℂ) 0.54 := by
    rw [hd,← frontier_ball 0 (by norm_num : (0.54:ℝ) ≠ 0)]
    exact (e.toHomeomorph.preimage_frontier _).symm
  rw [he,mem_preimage,mem_sphere_zero_iff_norm]
  have hu := Shifts.sq_dist ((0,0.54) : Plane) 0
  rw [sub_zero,map_zero,dist_zero_right] at hu
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 0.54)).mp
    (by unfold e; rw [← hu]; norm_num [Profile.sq])

theorem stream_vertical (r : ℝ) :
    Extension.field psi (0,r) = (0,2*r*g r) := by
  have hh : ContDiff ℝ ∞ (lin 0 1 * profile) := (lin_smooth 0 1).mul profile_smooth
  change (-(part (0,1) psi (0,r)),part (1,0) psi (0,r)) = _
  rw [psi,part_mul _ (lin_smooth 2 0) hh,part_mul _ (lin_smooth 2 0) hh]
  simp [part_lin,lin,profile,Profile.sq,g]
  ring

theorem field {p : Plane} (hp : p ∈ Chart.disk) :
    Tests.field test p = Extension.field psi p := by
  rw [Tests.field_eq,test_velocity (subset_closure hp)]
  simp [vectorEquiv_symm_apply,Extension.field]

theorem outward {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    Tests.field test (0,r) = (0,2*r*g r) ∧
    0 < (Tests.field test (0,r)).2 := by
  rw [field (vertical_inside hr),stream_vertical]
  exact ⟨rfl,mul_pos (mul_pos (by norm_num) hr.1) (g_pos hr)⟩

theorem crossing : ((0,0.54) : Plane) ∈ frontier D ∧
    0 < (Tests.field test (0,0.54)).2 :=
  ⟨vertical_wall,(outward (by constructor <;> norm_num : (0.54:ℝ) ∈ Ioo 0 1)).2⟩

end SingleControl.Quadrupole
