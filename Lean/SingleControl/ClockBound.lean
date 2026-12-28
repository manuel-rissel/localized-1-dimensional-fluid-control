module
public import SingleControl.ClockClamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Controlling accumulated primitive error uniformly -/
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

theorem Timing.bound (hr : ρ = R*h) (hw : Calibration.Preparation w)
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hf : Continuous f) (hM : 0 ≤ M)
    (hB : ∀ t ∈ Icc 0 T, |f t| ≤ M) (ht : t ∈ Icc 0 T) :
    (n:ℝ)*(κ*h) + |primitive (program T a ρ (netCost a b κ R w) σ w f) t -
      primitive f t| ≤ 2*(netCost a b κ R w + n*(4*ρ^2)*M) := by
  have hc : Continuous (level T a ρ (netCost a b κ R w) σ f) :=
    (hf.mul (mask_smooth _ _).continuous).add ((refund_smooth a).continuous.const_smul _)
  rw [program,Mesh.primitive_sum hc (shift_smooth hw σ).continuous,level,adjusted_integral hf]
  let L := n*(4*ρ^2)*M
  let d := netCost a b κ R w
  have hd : 0 ≤ d :=
    mul_nonneg (m.width ▸ mul_nonneg (Nat.cast_nonneg _) m.step.le)
      (add_nonneg hκ (mul_nonneg hR (mass_nonneg w)))
  have hr' : |(loss ρ T σ f + d)*primitive (refund a) t| ≤ L + d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (refund_le m.start t)).trans
      ((abs_add_le _ _).trans (add_le_add (m.loss_bound hf hM hB (right_mem_Icc.mpr m.time_pos.le))
        (abs_of_nonneg hd).le))
  have hs := m.shift_bound hw ht
  have ht' := m.loss_bound hf hM hB ht
  unfold loss at ht'
  have he := m.net hr w κ
  unfold L d at hr'
  rw [← le_sub_iff_add_le']
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1,(abs_le.mp ht').2,(abs_le.mp hr').1],
    by linarith [(abs_le.mp hs).2,(abs_le.mp ht').1,(abs_le.mp hr').2]⟩

end SingleControl.Clock
