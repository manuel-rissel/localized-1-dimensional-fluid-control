module

public import Planar.Approximation.Matching

/-! # Uniform diagonal continuity with a moving comparison velocity -/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set Metric

/-- This form permits strong convergence first in an auxiliary space
X and then in a weaker target space Y. The comparison data may depend
on the switch time as well as on the smooth vorticity. -/
theorem moving_diagonal {X Y W : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace W]
    {T η : ℝ} (hT : 0 < T) {D : Set W} (hD : IsCompact D)
    {S : ℝ → ℝ → X → X}
    (hi : ∀ s ∈ Icc 0 T, ∀ y, S s s y = y)
    (hc : ContinuousOn (fun p : ℝ × ℝ × X => S p.2.1 p.1 p.2.2)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T})
    (P : ℝ → W → X) (hP : ContinuousOn (fun z : ℝ × W => P z.1 z.2) (Icc 0 T ×ˢ D))
    {L : X → Y} (hL : Continuous L) (hη : 0 < η) :
    ∃ b ∈ Ioo 0 T, ∀ w ∈ D, dist (L (S T b (P b w))) (L (P T w)) < η := by
  let Y₀ (z : ℝ × W) := L (S T z.1 (P z.1 z.2))
  have hY : ContinuousOn Y₀ (Icc (0:ℝ) T ×ˢ D) := hL.comp_continuousOn
    (hc.comp (f := fun z : ℝ × W => (z.1,T,P z.1 z.2))
      (continuous_fst.continuousOn.prodMk (continuousOn_const.prodMk hP))
      (fun _ h => ⟨h.1.1,h.1.2,le_rfl⟩))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hD).uniformContinuousOn_of_continuous hY) _ hη
  obtain ⟨b,hb,hd⟩ := switch hT hδ
  refine ⟨b,hb,fun w hw => ?_⟩
  have hdist : dist (b,w) (T,w) < δ := by
    rw [Prod.dist_eq,dist_self,dist_comm b,Real.dist_eq,abs_of_pos (sub_pos.mpr hb.2)]
    exact max_lt hd hδ
  have he : Y₀ (T,w) = L (P T w) := by
    change L (S T T (P T w)) = _
    rw [hi T (right_mem_Icc.mpr hT.le)]
  rw [← he]
  exact hu _ ⟨Ioo_subset_Icc_self hb,hw⟩ _ ⟨right_mem_Icc.mpr hT.le,hw⟩ hdist

end Planar.Approximation
