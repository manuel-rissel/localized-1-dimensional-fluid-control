module
public import SingleControl.ClockLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Exact mass of the nonnegative pulse -/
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

open SingleControl.Signed (gamma gamma_smooth gamma_supported gamma_support gamma_integral)
variable {d : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}

theorem prep_nonnegative (hw : Calibration.Preparation w) (t : ℝ) : 0 ≤ w t := by
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · exact hw.nonneg t (Ioo_subset_Icc_self ht)
  rw [Function.notMem_support.mp (show t ∉ Function.support w from
    fun h => ht (hw.support (subset_tsupport _ h)))]

theorem gamma_nonnegative (hw : Calibration.Preparation w) (q : Pulse.Slot) (t : ℝ) :
    0 ≤ gamma w q.stop q.r t :=
  div_nonneg (prep_nonnegative hw _) q.pos.le

theorem prep_mass (hw : Calibration.Preparation w) : mass w = ∫ t in (0:ℝ)..1, w t := by
  simp only [mass,Real.norm_eq_abs,abs_of_nonneg (prep_nonnegative hw _)]

theorem pulse_total (hw : Calibration.Preparation w)
    (hi : Flux.times q.stop q.r ⊆ Icc 0 T) (hT : 0 ≤ T) :
    primitive (gamma w q.stop q.r) T = q.r * mass w := by
  have h : (Flux.times q.stop q.r).indicator (gamma w q.stop q.r) = gamma w q.stop q.r :=
    indicator_eq_self.mpr ((gamma_support hw.support q).1.trans Ioo_subset_Icc_self)
  rw [primitive,intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc,
    ← h,setIntegral_indicator (t := Flux.times q.stop q.r) measurableSet_Icc,
    inter_eq_self_of_subset_right hi,gamma_integral _ _ q.pos,prep_mass hw]

end SingleControl.Clock
