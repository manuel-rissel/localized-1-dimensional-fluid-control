module
public import SingleControl.ClockValid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Exact compensation of pulse mass and kick integrals -/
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

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.net (hr : ρ = R*h) (w : ℝ → ℝ) (κ : ℝ) :
    netCost a b κ R w = (n:ℝ)*(κ*h) + n*(ρ*mass w) := by
  rw [netCost,← m.width,hr]
  ring

theorem Timing.cancel (hr : ρ = R*h) (hw : Calibration.Preparation w)
    (hf : Continuous f) (κ : ℝ) :
    primitive (program T a ρ (netCost a b κ R w) σ w f) T + n*(-(κ*h)) =
      primitive f T := by
  rw [program,Mesh.primitive_sum _ (shift_smooth hw σ).continuous,level,
    m.adjusted_total hf,m.total hw,m.net hr]
  · ring
  exact (hf.mul (mask_smooth _ _).continuous).add
    ((refund_smooth a).continuous.const_smul _)

theorem Timing.shift_bound (hw : Calibration.Preparation w) (ht : t ∈ Icc 0 T) :
    |primitive (normalShift w σ) t| ≤ n*(ρ*mass w) := by
  have hc := (shift_smooth hw σ).continuous
  have hn (s : ℝ) (hs : 0 ≤ s) : primitive (normalShift w σ) s ≤ 0 := by
    rw [primitive,intervalIntegral.integral_of_le hs]
    exact integral_nonpos (fun t => shift_nonpos hw σ t)
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t T)
  rw [intervalIntegral.integral_of_le ht.2] at he
  have hd : (∫ x in Ioc t T, normalShift w σ x) ≤ 0 :=
    integral_nonpos (fun x => shift_nonpos hw σ x)
  rw [abs_of_nonpos (hn _ ht.1)]
  have hT := m.total hw
  unfold primitive at hT ⊢
  linarith

end SingleControl.Clock
