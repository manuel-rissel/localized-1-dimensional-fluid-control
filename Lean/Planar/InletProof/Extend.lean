module

public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Monotone
public import Boundary.Program

/-! # Continuous extension of a bounded monotone inlet coordinate -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {f : ℝ → ℝ}

/-- A bounded monotone label has one-sided limits, even for a flat
density at the two endpoints. No derivative bounds enter this extension. -/
theorem extend_label (hc : ContinuousOn f (Ioo 1 2))
    (hm : MonotoneOn f (Ioo 1 2) ∨ AntitoneOn f (Ioo 1 2))
    (hr : MapsTo f (Ioo 1 2) (Ioo 1 2)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Ioo 1 2) := by
  have hn : (Ioo (1:ℝ) 2).Nonempty := ⟨3/2,by constructor <;> norm_num⟩
  have hl : BddBelow (f '' Ioo 1 2) := ⟨1,by rintro _ ⟨x,hx,rfl⟩; exact (hr hx).1.le⟩
  have hu : BddAbove (f '' Ioo 1 2) := ⟨2,by rintro _ ⟨x,hx,rfl⟩; exact (hr hx).2.le⟩
  have he : ContinuousOn (extendFrom (Ioo 1 2) f) (Icc 1 2) := by
    rcases hm with h|h
    · exact continuousOn_Icc_extendFrom_Ioo hc
        (h.tendsto_nhdsWithin_Ioo_right hn hl) (h.tendsto_nhdsWithin_Ioo_left hn hu)
    · exact continuousOn_Icc_extendFrom_Ioo hc
        (h.tendsto_nhdsWithin_Ioo_right hn hu) (h.tendsto_nhdsWithin_Ioo_left hn hl)
  let clip (x : ℝ) := max 1 (min 2 x)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨extendFrom (Ioo 1 2) f ∘ clip,he.comp_continuous hclip (fun x => ?_),?_⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · intro x hx
    rw [Function.comp_apply,show clip x = x from by
      simp only [clip,min_eq_right hx.2.le,max_eq_right hx.1.le]]
    exact extendFrom_extends hc x hx

end Planar.InletProof
