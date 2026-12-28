module
public import SingleControl.CalibrationCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Arclength redistribution without any test-dependent choices -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

variable {A₀ : ℝ} {κ₀ ψ φ : ℝ → ℝ}

namespace Tiles
variable (g : Tiles L ℓ r R A₀ p u a κ₀ ψ φ)

def ratio (i : ι) := (∫ s in g.region i, ψ s) / (∫ s in g.region i, g.window i s)

def atom (i : ι) (s : ℝ) := g.ratio i * g.window i s - ψ s

def deviation (s : ℝ) := ∑ i, (g.region i).indicator (g.atom i) s

theorem measured_deviation : Measurable g.deviation :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_const.mul (g.shape i)).sub g.trace).indicator (g.measured i)

theorem dev_on {i : ι} (hs : s ∈ g.region i) : g.deviation s = g.atom i s := by
  unfold deviation
  rw [Finset.sum_eq_single i,indicator_of_mem hs]
  · exact fun j _ hj => indicator_of_notMem (fun h => hj (g.disjoint s j i h hs)) _
  simp

theorem dev_off (hs : ∀ i, s ∉ g.region i) : g.deviation s = 0 :=
  Finset.sum_eq_zero (fun i _ => indicator_of_notMem (hs i) _)

omit [Fintype ι] in
theorem atom_bound {i : ι} (hs : s ∈ g.region i) : |g.atom i s| ≤ R/r*R+R := by
  have hr := g.lo
  have hR := g.hi
  refine (abs_sub _ _).trans (add_le_add ?_ (g.bounded _ (g.inner i hs)))
  rw [abs_mul]
  exact mul_le_mul (g.controls i ⟨s,hs⟩).ratio (g.size _ _ hs) (abs_nonneg _) (by positivity)

theorem dev_bound (_hs : s ∈ Ico (0:ℝ) L) : |g.deviation s| ≤ R/r*R+R := by
  by_cases h : ∃ i, s ∈ g.region i
  · obtain ⟨i,hi⟩ := h
    rw [g.dev_on hi]
    exact g.atom_bound hi
  rw [g.dev_off (not_exists.mp h),abs_zero]
  have hr := g.lo
  have hR := g.hi
  positivity

theorem nominal_bound (hs : s ∈ Ico (0:ℝ) L) :
    |nominal p u a κ₀ A₀ s - (ψ s + g.deviation s)| ≤ R/r*R*(R/r)*ℓ := by
  by_cases h : ∃ i, s ∈ g.region i
  · obtain ⟨i,hi⟩ := h
    rw [nominal,g.selected i s hi,Finset.sum_eq_single i,g.calibrated i s hi,
      g.dev_on hi,atom,add_sub_cancel]
    · exact (g.controls i ⟨s,hi⟩).atom_diff g.gain (g.size i s hi) (g.regular i s hi)
    · exact fun j _ hj => by rw [g.other i s hi j hj,zero_mul]
    simp
  have hz := not_exists.mp h
  have he := g.off s hs hz
  rw [nominal,he.2,he.1,g.dev_off hz,zero_mul,mul_zero,add_zero,sub_zero,abs_zero]
  have hr := g.lo
  have hR := g.hi
  have hℓ := g.width
  positivity

end Tiles

end SingleControl.Calibration
