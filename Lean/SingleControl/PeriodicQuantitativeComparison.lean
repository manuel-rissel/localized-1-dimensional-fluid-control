module
public import SingleControl.PeriodicQuantitativeBounds
public import SingleControl.WeakTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A common comparison estimate for two periodic solutions -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

def size (j : ℕ) (x : SmoothField) := ‖realize j x‖ ^ 2

def gap (j : ℕ) (x y : SmoothField) := ‖realize j x - realize j y‖ ^ 2

theorem gap_eq (j : ℕ) (x y : SmoothField) : gap j x y = size j (x-y) := by
  rw [gap,size,map_sub]

def weight (j : ℕ) (x y : SmoothField) := size (j+1) x + size (j+1) y

theorem weight_nn (j : ℕ) (x y : SmoothField) : 0 ≤ weight j x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Coefficients of a Gronwall inequality, uniform over a viscosity interval.
The entire squared-in-time high norms enter the rate. -/
structure Comparison (j : ℕ) (l L : ℝ) where
  d : ℝ
  a : ℝ
  c : ℝ
  r : ℝ
  q : ℝ
  k : ℝ
  p : ℝ
  hd : 0 < d
  ha : 0 ≤ a
  hc : 0 ≤ c
  hr : 0 ≤ r
  hq : 0 ≤ q
  hk : 0 ≤ k
  hp : 0 ≤ p
  E : SmoothField → ℝ
  nonneg : ∀ u, 0 ≤ E u
  lower : ∀ u, size j u ≤ k * E u
  upper : ∀ u, E u ≤ p * size j u
  law : ∀ {ν μ T : ℝ}, ν ∈ Icc l L → μ ∈ Icc l L →
    ∀ (u : Reference ν T) (v : Reference μ T) (t : ℝ), t ∈ Icc 0 T →
      ∃ D, HasDerivAt (fun s => E (u.state s - v.state s)) D t ∧
        D + d * gap (j+1) (u.state t) (v.state t) ≤
          (a + c * weight j (u.state t) (v.state t)) * E (u.state t - v.state t) +
          (r * gap (j-1) (field u.force t) (field v.force t) +
            q * (ν-μ)^2 * weight j (u.state t) (v.state t))

open PhysicalDriftLipschitz (stokes)
open TorusSobolev PhysicalControlReachability
open ViscousProfiles
open PhysicalTranslatedControl (laplacianField)

def adjusted (ν μ : ℝ) (v g : SmoothField) := g + (ν-μ) • laplacianField v

theorem adjusted_rhs (m : ℕ) (ν μ : ℝ) (v g : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence v p = 0) :
    rhs m μ v g = rhs m ν v (adjusted ν μ v g) := by
  change projection (m : ℝ) (realize m g) - μ • stokes m v - _ =
    projection (m : ℝ) (realize m (g + (ν-μ) • laplacianField v)) - ν • stokes m v - _
  have he : projection (m : ℝ) (realize m (laplacianField v)) = stokes m v :=
    projection_viscousSobolev m v (smooth v) (periodic v) hv
  rw [map_add,map_smul,map_add,
    show projection (m : ℝ) ((ν-μ) • realize m (laplacianField v)) =
      (ν-μ) • projection (m : ℝ) (realize m (laplacianField v)) from
      ((projection (m : ℝ)).restrictScalars ℝ).map_smul _ _,he,sub_smul]
  abel

end SingleControl.PeriodicQuantitative
