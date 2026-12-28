module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnMeanConnection
public import FlowAnalysis.MeanCorrectionTimeSupport

@[expose] public section

/-!
# Common time support and endpoint plateaus of the mean-preserving connection

The compact time set is fixed by the return schedule before either endpoint
is chosen. The corrected physical control vanishes outside that same set.
The path has exact endpoint plateaus; the final plateau requires the necessary
equality of endpoint means.
-/

noncomputable section

namespace FlowAnalysis.ReturnMeanTimeSupport

open Set Filter Periodization LocalTorusForcing TorusFourier
open ReturnCharacteristicData ReturnCharacteristicFields ReturnMeanConnection PhysicalMean
open scoped Topology

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def timeRegion (d : Data ω) : Set ℝ :=
  tsupport (SmoothFlowWords.visitingWindow d.word) ∪ tsupport (U d)

theorem timeRegion_closed (d : Data ω) : IsClosed (timeRegion d) :=
  isClosed_closure.union isClosed_closure

theorem timeRegion_subset (d : Data ω) : timeRegion d ⊆ Ioo (0 : ℝ) 1 :=
  union_subset (SmoothFlowWords.visitingWindow_tsupport_subset d.word) (U_tsupport_subset d)

theorem timeRegion_compact (d : Data ω) : IsCompact (timeRegion d) :=
  isCompact_Icc.of_isClosed_subset (timeRegion_closed d)
    ((timeRegion_subset d).trans Ioo_subset_Icc_self)

theorem control_time_tsupport (d : Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) :
    tsupport (ReturnMeanConnection.control d b v₀ v₁) ⊆ timeRegion d :=
  (MeanCorrectionTimeSupport.control_time_tsupport_subset (correctionData d b)
    (rawPath d v₀ v₁) (rawControl d v₀ v₁) (physicalMean v₀)
    (rawPath_contDiff d v₀ v₁ h₀ h₁) (rawControl_contDiff d v₀ v₁ h₀ h₁)
    (rawPath_periodic d v₀ v₁ hp₀ hp₁) (rawPath_equation d v₀ v₁ h₀ h₁)).trans
      (union_subset_union ((rawControl_time_tsupport d v₀ v₁).trans
        (cutoff_time_tsupport d)) Subset.rfl)

theorem control_time_tsupport_subset (d : Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) :
    tsupport (ReturnMeanConnection.control d b v₀ v₁) ⊆ Ioo (0 : ℝ) 1 :=
  (control_time_tsupport d b v₀ v₁ h₀ h₁ hp₀ hp₁).trans (timeRegion_subset d)

theorem control_joint_tsupport (d : Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) :
    tsupport (Function.uncurry (ReturnMeanConnection.control d b v₀ v₁)) ⊆
      timeRegion d ×ˢ (toTorus ⁻¹' (tsupport d.χ ∪ tsupport b.value)) := by
  apply closure_minimal _ ((timeRegion_closed d).prod
    ((isClosed_closure.union isClosed_closure).preimage toTorus_continuous))
  rintro ⟨t, p⟩ h
  constructor
  · apply control_time_tsupport d b v₀ v₁ h₀ h₁ hp₀ hp₁
    apply subset_tsupport
    intro hz
    exact h (congrFun hz p)
  · exact control_tsupport_subset d b v₀ v₁ t (subset_tsupport _ h)

theorem exists_common_initial_plateau (d : Data ω) (b : NormalizedLocalizedBump.Data ω) :
    ∃ l r : ℝ, (0 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Plane → Plane,
      path d b v₀ v₁ t = v₀ := by
  obtain ⟨l, r, h0, hp⟩ := ReturnCharacteristicFields.exists_common_initial_plateau d
  refine ⟨l, r, h0, ?_⟩
  intro t ht v₀ v₁
  have he := hp t ht v₀ v₁
  exact (LocalizedMeanCorrection.field_eq_at_same_mean (correctionData d b)
    (rawPath d v₀ v₁) (physicalMean v₀) t (congrArg physicalMean he)).trans he

theorem exists_common_final_plateau (d : Data ω) (b : NormalizedLocalizedBump.Data ω) :
    ∃ l r : ℝ, (1 : ℝ) ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, ∀ v₀ v₁ : Plane → Plane,
      physicalMean v₁ = physicalMean v₀ → path d b v₀ v₁ t = v₁ := by
  obtain ⟨l, r, h1, hp⟩ := ReturnCharacteristicFields.exists_common_final_plateau d
  refine ⟨l, r, h1, ?_⟩
  intro t ht v₀ v₁ hm
  have he := hp t ht v₀ v₁
  exact (LocalizedMeanCorrection.field_eq_at_same_mean (correctionData d b)
    (rawPath d v₀ v₁) (physicalMean v₀) t ((congrArg physicalMean he).trans hm)).trans he

/-- The same endpoint neighborhood works for every pair of smooth periodic
endpoints. Both the background velocity and corrected control vanish there. -/
theorem exists_common_zero_interval (d : Data ω) (b : NormalizedLocalizedBump.Data ω)
    (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ l r : ℝ, a ∈ Ioo l r ∧ ∀ t ∈ Ioo l r, U d t = 0 ∧
      ∀ (v₀ v₁ : Plane → Plane) (_h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀)
        (_h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
        (_hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (_hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
        ReturnMeanConnection.control d b v₀ v₁ t = 0 := by
  have hn : a ∉ timeRegion d := by
    intro h
    have hi := timeRegion_subset d h
    rcases ha with rfl | rfl <;> simp at hi
  obtain ⟨l, r, ha, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((timeRegion_closed d).isOpen_compl.mem_nhds hn)
  refine ⟨l, r, ha, ?_⟩
  intro t ht
  refine ⟨image_eq_zero_of_notMem_tsupport (fun h => hs ht (Or.inr h)), ?_⟩
  intro v₀ v₁ h₀ h₁ hp₀ hp₁
  exact image_eq_zero_of_notMem_tsupport
    (fun h => hs ht (control_time_tsupport d b v₀ v₁ h₀ h₁ hp₀ hp₁ h))

end FlowAnalysis.ReturnMeanTimeSupport
