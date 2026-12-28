module
public import Boundary.Spatial
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Essential velocity bounds along continuous L² paths

On a uniformly bounded path, the essential supremum is lower
semicontinuous in time. Indeed a strongly convergent sequence in L²
admits an almost everywhere convergent subsequence, so each common
pointwise bound passes to the limit.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology

variable {Ω : Set Plane}
local notation "μ" => volume.restrict Ω

/-- The least nonnegative essential bound, used on essentially bounded fields. -/
def velocitySize (u : H Ω) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ a}

theorem velocitySize_nonneg (u : H Ω) : 0 ≤ velocitySize u :=
  Real.sInf_nonneg (fun _ h => h.1)

theorem velocitySize_le {u : H Ω} {a : ℝ} (ha : 0 ≤ a) (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ a) :
    velocitySize u ≤ a :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨ha,hu⟩

theorem velocitySize_bound {u : H Ω} {a : ℝ} (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ a) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ velocitySize u := by
  let E := {b : ℝ | 0 ≤ b ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ b}
  have hn : E.Nonempty := ⟨max 0 a,le_max_left _ _,hu.mono (fun _ h => h.trans (le_max_right _ _))⟩
  obtain ⟨b,_,hb,he⟩ := exists_seq_tendsto_sInf hn ⟨0,fun _ h => h.1⟩
  filter_upwards [ae_all_iff.mpr (fun n => (he n).2)] with x hx
  exact ge_of_tendsto' hb hx

theorem velocitySize_integrable {S M : ℝ} {U : ℝ → H Ω}
    (hc : ContinuousOn U (Icc 0 S)) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 S, ∀ᵐ x ∂μ, ‖U t x‖ ≤ M) :
    IntegrableOn (fun t => velocitySize (U t)) (Icc 0 S) := by
  have hl : LowerSemicontinuous (fun t : Icc 0 S => velocitySize (U t)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    apply IsSeqClosed.isClosed
    intro s t hs ht
    have hu : Tendsto (fun n => U (s n)) atTop (𝓝 (U t)) :=
      ((continuousOn_iff_continuous_domRestrict.mp hc).tendsto t).comp ht
    obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
    apply velocitySize_le ((velocitySize_nonneg _).trans (hs 0))
    filter_upwards [hk,ae_all_iff.mpr (fun n => velocitySize_bound (hb (s n) (s n).property))]
      with x hx he
    exact le_of_tendsto' hx.norm (fun n => (he (k n)).trans (hs (k n)))
  have hm : AEMeasurable (fun t => velocitySize (U t)) (volume.restrict (Icc 0 S)) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr hl.measurable.aemeasurable
  refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (velocitySize_nonneg _)]
  exact velocitySize_le hM (hb t ht)

end LocalizedBoundary
