module
public import SingleControl.ClockDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # One common compact time support avoiding every jump -/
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

def cover (w : ℝ → ℝ) (σ : Fin n → Pulse.Slot) :=
  ⋃ i, tsupport (gamma w (σ i).stop (σ i).r)

theorem cover_compact (hw : Calibration.Preparation w) (σ : Fin n → Pulse.Slot) :
    IsCompact (cover w σ) :=
  isCompact_iUnion (fun i => isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((gamma_supported hw.support (σ i)).trans Ioo_subset_Icc_self))

theorem shift_support (w : ℝ → ℝ) (σ : Fin n → Pulse.Slot) :
    tsupport (normalShift w σ) ⊆ cover w σ := by
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun i => isClosed_tsupport _))
  intro t ht
  by_contra he
  apply ht
  unfold normalShift Mesh.total
  apply Finset.sum_eq_zero
  intro j _
  have hq : gamma w (σ j).stop (σ j).r t = 0 :=
    by_contra (fun h => he (mem_iUnion.mpr ⟨j,subset_tsupport _ h⟩))
  exact (congrArg Neg.neg hq).trans neg_zero

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.covers (hw : Calibration.Preparation w) : cover w σ ⊆ Ioo 0 T := by
  intro t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  simpa only [sub_self] using m.packed.inside i (gamma_supported hw.support (σ i) hi)

theorem Timing.clear (hw : Calibration.Preparation w) (i : Fin n) :
    (σ i).stop ∉ cover w σ := by
  intro hi
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  have ht := gamma_supported hw.support (σ j) hj
  have hij : i < j := m.mono.lt_iff_lt.mp ht.2
  exact ht.1.not_ge ((le_add_of_nonneg_right (show 0 ≤ 1/4*h by linarith [m.step])).trans
    (m.before hij))

end SingleControl.Clock
