module
public import SingleControl.ClockMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Integrating errors supported on the short mask intervals -/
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

variable {M : ℝ}

theorem integrate_change (hI : MeasurableSet I) (hM : 0 ≤ M) (hi : IntegrableOn f I)
    (hb : ∀ t ∈ I, f t ≤ M) (he : ∀ t ∉ changeSet ρ σ, f t = 0) :
    (∫ t in I, f t) ≤ n*(4*ρ^2)*M := by
  have hm : volume (changeSet ρ σ) ≠ ⊤ :=
    (isCompact_iUnion (fun _ => isCompact_Icc)).measure_lt_top.ne
  have h' : Integrable (fun _ => M) (volume.restrict (changeSet ρ σ)) :=
    integrableOn_const hm
  have he' : (changeSet ρ σ).indicator f = f :=
    indicator_eq_self.mpr (fun t ht => by_contra fun hn => ht (he t hn))
  refine (congrArg (fun p : ℝ → ℝ => ∫ t in I, p t) he'.symm).trans_le ?_
  rw [setIntegral_indicator (changeSet_meas ρ σ)]
  have hsub : I ∩ changeSet ρ σ ⊆ changeSet ρ σ := inter_subset_right
  have hu : IntegrableOn (fun _ => M) (I ∩ changeSet ρ σ) :=
    h'.mono_measure (Measure.restrict_mono_set _ hsub)
  refine (setIntegral_mono_on (hi.mono_set inter_subset_left) hu
    (hI.inter (changeSet_meas ρ σ)) (fun t ht => hb t ht.1)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((measureReal_mono hsub hm).trans (change_measure ρ σ)) hM

end SingleControl.Clock
