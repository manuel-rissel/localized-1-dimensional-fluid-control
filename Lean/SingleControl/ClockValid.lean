module
public import SingleControl.ClockProgram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform smoothness and support for all parameters -/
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

theorem Timing.support (hw : Calibration.Preparation w)
    (hI : I ⊆ Ioo 0 T) : region a ρ I σ w ⊆ Ioo 0 T :=
  union_subset (union_subset (inter_subset_left.trans hI)
    (fun _ ht => ⟨by linarith [m.start,ht.1],by
      have hv : 0 ≤ (n:ℝ)*h := mul_nonneg (by positivity) m.step.le
      linarith [m.start,m.width,ht.2,m.finish]⟩)) (m.covers hw)

theorem Timing.free (hw : Calibration.Preparation w) (I : Set ℝ) (i : Fin n) :
    (σ i).stop ∉ region a ρ I σ w := by
  rintro ((h|h)|h)
  · exact m.vanishes i h.2
  · linarith [m.start,m.step,h.2,(m.span i).1]
  exact m.clear hw i h

theorem Timing.valid (hw : Calibration.Preparation w) (ha : Cone.Background T T I A) (d : ℝ) :
    Cone.Background T T (region a ρ I σ w) (fun k => program T a ρ d σ w (A k)) := by
  have hu := program_joint (ρ := ρ) (T := T) (a := a) (d := d) (σ := σ) (A := A)
    ⟨fun k => (ha.valid k).smooth,ha.joint⟩ hw
  refine JointWall.background hu.1
    (((ha.compact.inter_right (isClosed_tsupport _)).union isCompact_Icc).union
      (cover_compact hw σ)) (m.support hw ?_) (fun k => program_support m.start (ha.common k)) hu.2
  simpa only [sub_self] using ha.inner

end SingleControl.Clock
