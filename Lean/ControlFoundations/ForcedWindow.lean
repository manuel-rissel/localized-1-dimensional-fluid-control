module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedPrefix

/-!
# Prescribed forces on a bounded time window

Restricting a smooth physical force to a measurable time set preserves
the required Bochner regularity. The endpoints may be jump times.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedWindow

open Set MeasureTheory FlowAnalysis Registry PhysicalObservations
open PhysicalForcedReference RealSmoothSobolev
open CanonicalLinearizedProjection (Family)
open scoped ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder

def window (τ S : ℝ) (F : Family) (t : ℝ) : L2 :=
  if t ≤ S then (if t ≤ τ then 0 else physical (field F (t-τ))) else 0

theorem physical_real (v : SmoothField) : IsReal (physical v) := by
  rw [← toL2_representativeField]
  intro i
  filter_upwards [Momentum.toL2_component_ae (representativeField v) i] with q hq
  rw [hq,Complex.conj_ofReal]

/-- The smooth field can have arbitrary spatial average and divergence.
The temporal cutoff need only be measurable. -/
theorem prescribed_indicator (r : ℕ) (T τ : ℝ) (F : Family)
    {A : Set ℝ} (hA : MeasurableSet A) :
    PrescribedForce r T (A.indicator (fun t => physical (field F (t-τ)))) := by
  let m := max 2 r - 1
  let v : ℝ → PeriodRealSobolev.Space period_pos (m : ℝ) := fun t =>
    PeriodRealSobolev.rescale period_pos (m : ℝ) (realize m (field F (t-τ)))
  have hcont : Continuous v := (PeriodRealSobolev.rescale period_pos (m : ℝ)).continuous.comp
    ((field_contDiff F m).continuous.comp (continuous_id.sub continuous_const))
  have hmem : MemLp v 2 (volume.restrict (Icc 0 T)) := by
    apply (memLp_two_iff_integrable_sq_norm hcont.stronglyMeasurable.aestronglyMeasurable).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (hcont.norm.pow 2).continuousOn
  constructor
  · refine ForceBochner.memL2Hs_iff.mpr ⟨_, hmem.indicator hA, ?_⟩
    filter_upwards [] with t
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht,indicator_of_mem ht]
      exact realization_realize m _
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
      rfl
  · filter_upwards [] with t
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
      exact physical_real _
    · rw [indicator_of_notMem ht,← ForcedPrefix.physical_zero]
      exact physical_real _

theorem window_eq (τ S : ℝ) (F : Family) :
    window τ S F = (Ioc τ S).indicator (fun t => physical (field F (t-τ))) := by
  funext t
  by_cases h : t ≤ S
  · by_cases h' : t ≤ τ
    · rw [window,ite_eq_left h,ite_eq_left h',indicator_of_notMem
        (show t ∉ Ioc τ S from fun ht => h'.not_gt ht.1)]
    · rw [window,ite_eq_left h,ite_eq_right h',indicator_of_mem
        (show t ∈ Ioc τ S from ⟨lt_of_not_ge h',h⟩)]
  · rw [window,ite_eq_right h,indicator_of_notMem
      (show t ∉ Ioc τ S from fun ht => h ht.2)]

theorem prescribed (r : ℕ) (T τ S : ℝ) (F : Family) :
    PrescribedForce r T (window τ S F) := by
  rw [window_eq]
  exact prescribed_indicator r T τ F measurableSet_Ioc

end ControlFoundations.ForcedWindow
