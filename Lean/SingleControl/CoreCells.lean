module
public import SingleControl.Core
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cells meeting a compact subset -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ K : Set Plane} {ε h : ℝ} {i j : Index} {x y : Plane}

def touching (h : ℝ) (K : Set Plane) : Set Index :=
  {i | ∃ x ∈ K, x ∈ closedCell h i}

/-- In one coordinate a closed square includes both endpoints. -/
theorem coordinate (hh : 0 < h) {x : ℝ} {i : ℤ}
    (hx : x ∈ Icc (h*i) (h*(i+1))) :
    (i : ℝ) ≤ x/h ∧ x/h ≤ (i:ℝ)+1 :=
  ⟨(le_div_iff₀ hh).mpr (by rw [mul_comm]; exact hx.1),
    (div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hx.2)⟩

theorem coordinate_bound (hh : 0 < h) {x R : ℝ} {i : ℤ}
    (hx : x ∈ Icc (h*i) (h*(i+1))) (hR : ‖x/h‖ ≤ R) :
    i ∈ Icc (-(⌈R⌉+1)) ⌈R⌉ := by
  rw [Real.norm_eq_abs,abs_le] at hR
  have hu := coordinate hh hx
  have hl : -((⌈R⌉:ℝ)+1) ≤ (i:ℝ) := by linarith [Int.le_ceil R]
  have hr : (i:ℝ) ≤ (⌈R⌉:ℝ) := hu.1.trans (hR.2.trans (Int.le_ceil R))
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

theorem touching_finite (hh : 0 < h) (hk : IsCompact K) : (touching h K).Finite := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn
    ((continuous_fst.div_const h).prodMk (continuous_snd.div_const h)).continuousOn
  refine ((finite_Icc (-(⌈R⌉+1)) ⌈R⌉).prod (finite_Icc (-(⌈R⌉+1)) ⌈R⌉)).subset ?_
  rintro i ⟨x,hx,hi⟩
  have hb := hR x hx
  rw [Prod.norm_def,max_le_iff] at hb
  exact ⟨coordinate_bound hh hi.1 hb.1,coordinate_bound hh hi.2 hb.2⟩

theorem containing_cell (hh : 0 < h) (x : Plane) : ∃ i : Index, x ∈ cell h i := by
  have hi (u : ℝ) : u ∈ Ico (h*⌊u/h⌋) (h*(⌊u/h⌋+1)) := by
    refine ⟨?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hh).mp (Int.floor_le _)
    · rw [mul_comm]
      exact (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  exact ⟨(⌊x.1/h⌋,⌊x.2/h⌋),hi _,hi _⟩

theorem in_closed {h : ℝ} {i : Index} : cell h i ⊆ closedCell h i :=
  fun _ hx => ⟨Ico_subset_Icc_self hx.1,Ico_subset_Icc_self hx.2⟩

theorem coordinate_dist {x y : ℝ} {i : ℤ}
    (hx : x ∈ Icc (h*i) (h*(i+1))) (hy : y ∈ Icc (h*i) (h*(i+1))) :
    dist x y ≤ h := by
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem diameter_le (hx : x ∈ closedCell h i) (hy : y ∈ closedCell h i) : dist x y ≤ h := by
  rw [Prod.dist_eq]
  exact max_le (coordinate_dist hx.1 hy.1) (coordinate_dist hx.2 hy.2)

theorem neighbor_coord (hh : 0 < h) {x : ℝ} {i j : ℤ}
    (hi : x ∈ Icc (h*i) (h*(i+1))) (hj : x ∈ Icc (h*j) (h*(j+1))) :
    i = j ∨ |i-j| = 1 := by
  have h₁ : i ≤ j+1 := by exact_mod_cast ((coordinate hh hi).1.trans (coordinate hh hj).2)
  have h₂ : j ≤ i+1 := by exact_mod_cast ((coordinate hh hj).1.trans (coordinate hh hi).2)
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  omega

end SingleControl.Lattice
