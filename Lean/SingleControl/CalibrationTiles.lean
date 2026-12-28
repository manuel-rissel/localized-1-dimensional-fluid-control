module
public import SingleControl.CalibrationStrength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Data of the arclength cells on selected branches -/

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

/-- The sets consist of the retained arclength cells in a single period.
Unselected cells have empty set here. The spatial index can include
both a level and a branch. Copies use signed central values and signed
target integrals, giving the same level multiplier by strength_copy. -/
structure Tiles (L ℓ r R A₀ : ℝ) (p : Preparation b) (u : ι → ℝ) (a : ι → ℝ → ℝ)
    (κ₀ ψ φ : ℝ → ℝ) where
  region : ι → Set ℝ
  center : ι → ℝ
  slope : ι → ℝ
  window : ι → ℝ → ℝ
  lo : 0 < r
  hi : 0 < R
  gain : 0 < A₀
  width : 0 < ℓ
  inner : ∀ i, region i ⊆ Ico 0 L
  measured : ∀ i, MeasurableSet (region i)
  disjoint : ∀ s i j, s ∈ region i → s ∈ region j → i = j
  small : ∀ i s, s ∈ region i → |s-center i| ≤ R*ℓ
  middle : ∀ i, center i ∈ Icc 0 L
  bounded : ∀ s ∈ Ico (0:ℝ) L, |ψ s| ≤ R
  trace : Measurable ψ
  off : ∀ s ∈ Ico (0:ℝ) L, (∀ i, s ∉ region i) → ψ s = 0 ∧ κ₀ s = 0
  shape : ∀ i, Measurable (window i)
  size : ∀ i s, s ∈ region i → |window i s| ≤ R
  regular : ∀ i s, s ∈ region i → |φ s - φ (center i)| ≤ R*ℓ
  controls : ∀ i, (region i).Nonempty →
    Bounds ℓ r R (slope i) (p.M₀ (u i)) (φ (center i))
      (∫ s in region i, window i s) (∫ s in region i, ψ s)
  selected : ∀ i s, s ∈ region i → κ₀ s = 1/slope i
  other : ∀ i s, s ∈ region i → ∀ j, j ≠ i → a j s = 0
  calibrated : ∀ i s, s ∈ region i →
    a i s = strength A₀ (slope i) (p.M₀ (u i)) (φ (center i))
      (∫ y in region i, window i y) (∫ y in region i, ψ y) * φ s * window i s

end SingleControl.Calibration
