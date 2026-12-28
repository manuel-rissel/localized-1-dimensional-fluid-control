module
public import SingleControl.AppendixWallBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Turning uniform bounds on the closed domain into lift bounds -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (smooth_slice smooth_time wall)
open Planar.WallData (HasTrace read read_ae joint_restrict restrictTo read_derivative joint_read)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T B l r : ℝ} {β : ℝ → ℝ} {F : ℝ → H Ω}
  {g : Flow}

/-- A single domain constant controls both pointwise and L² estimates. -/
def factor (_dom : Domain Ω Γ) : ℝ :=
  1 + (measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹

theorem one_le_factor (dom : Domain Ω Γ) : 1 ≤ factor dom := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem factor_pos (dom : Domain Ω Γ) : 0 < factor dom :=
  zero_lt_one.trans_le (one_le_factor dom)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}

omit [NormedSpace ℝ E] in
theorem factor_norm (dom : Domain Ω Γ) {u : Lp E 2 (volume.restrict Ω)}
    (hB : 0 ≤ B) (h : ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ B) :
    ‖u‖ ≤ factor dom * B := by
  let _ := Planar.WallData.finite dom
  exact (Lp.norm_le_of_ae_bound hB h).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB)

theorem read_bound (dom : Domain Ω Γ) (hf : Continuous f) (hB : 0 ≤ B)
    (h : ∀ x ∈ closure Ω, factor dom * ‖f x‖ ≤ B) :
    ‖read dom hf‖ ≤ B ∧ ∀ᵐ x ∂volume.restrict Ω, ‖read dom hf x‖ ≤ B := by
  have hp := factor_pos dom
  have hv : ∀ᵐ x ∂volume.restrict Ω, ‖read dom hf x‖ ≤ B / factor dom := by
    filter_upwards [read_ae dom hf,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
    rw [hx,le_div_iff₀ hp,mul_comm]
    exact h _ (subset_closure hi)
  refine ⟨(factor_norm dom (div_nonneg hB hp.le) hv).trans_eq (mul_div_cancel₀ _ hp.ne'),?_⟩
  exact hv.mono fun _ hx => hx.trans (div_le_self hB (one_le_factor dom))

/-- Data at a single mesh size. The time-variation constraint is local
and will only be used over the enlarged slot. -/
structure Ambient (dom : Domain Ω Γ) (T B : ℝ) (β : ℝ → ℝ) (F : ℝ → H Ω)
    (g : Flow) : Prop where
  positive : 0 ≤ B
  control : Continuous β
  amplitude : ∀ t ∈ Icc 0 T, |β t| ≤ B
  force : MemLp F 2 (time T)
  energy : (∫ t in Icc 0 T, ‖F t‖^2) ≤ B
  smooth : ContDiff ℝ ∞ (Function.uncurry g)
  height : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, factor dom * ‖g t x‖ ≤ B
  slope : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, factor dom * ‖Spatial.gradient (g t) x‖ ≤ B

end SingleControl.ImpulseGeneral
