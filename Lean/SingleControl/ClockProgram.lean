module
public import SingleControl.ClockCoverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The masked background and exactly compensated scalar train -/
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

def netCost (a b κ R : ℝ) (w : ℝ → ℝ) := (b-a)*(κ+R*mass w)

def level (T a ρ d : ℝ) (σ : Fin n → Pulse.Slot) (f : ℝ → ℝ) :=
  adjusted ρ σ a (loss ρ T σ f + d) f

def program (T a ρ d : ℝ) (σ : Fin n → Pulse.Slot) (w f : ℝ → ℝ) :=
  level T a ρ d σ f + normalShift w σ

def region (a ρ : ℝ) (I : Set ℝ) (σ : Fin n → Pulse.Slot) (w : ℝ → ℝ) :=
  (I ∩ tsupport (mask ρ σ)) ∪ Icc (a/4) (a/2) ∪ cover w σ

theorem program_joint (ha : SmoothFamily A) (hw : Calibration.Preparation w) :
    SmoothFamily (fun k => program T a ρ d σ w (A k)) := by
  have hm := ha.mult (mask_smooth ρ σ)
  have hs : Continuous (fun k => loss ρ T σ (A k) + d) :=
    ((ha.primitive_end T).sub (hm.primitive_end T)).add continuous_const
  exact (hm.plus (scale_family hs (refund_smooth a))).plus
    (fixed_family K (shift_smooth hw σ))

theorem program_support (ha : 0 < a) (hf : tsupport f ⊆ I) :
    tsupport (program T a ρ d σ w f) ⊆ region a ρ I σ w := by
  apply (tsupport_add _ _).trans
  refine union_subset_union ((tsupport_add _ _).trans (union_subset_union ?_ ?_))
    (shift_support _ _)
  · exact subset_inter (tsupport_mul_subset_left.trans hf) tsupport_mul_subset_right
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  exact refund_support ha (subset_tsupport _ (show refund a t ≠ 0 from
    fun he => ht (by simp [he])))

end SingleControl.Clock
