module
public import SingleControl.WordArea
public import SingleControl.PairedMoves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One-sided preservation of the domain off the active wall patch -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


theorem one_sided (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (ho : IsOpen U) (he : Disjoint U (frontier Ω ∩ E))
    {x : Plane} (hx : x ∈ Ω) (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc (0:ℝ) t, Z.Φ s x ∈ U) : Z.Φ t x ∈ Ω := by
  let D := {s : ℝ | Z.Φ s x ∈ Ω}
  have hc : Continuous (fun s => Z.Φ s x) := Z.joint.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hd : IsOpen D := dom.isOpen.preimage hc
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (hs' : s ∉ D) : s ∈ interior Dᶜ := by
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (ho.mem_nhds (hp s hs)))
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ball_mem_nhds s (half_pos hδ)] with b hb
    rw [mem_ball,Real.dist_eq] at hb
    intro hy
    apply hs'
    have hi := flow_inside dom Z hz ho he (t := s-b) (x := Z.Φ b x) hy
    rw [show Z.Φ (s-b) (Z.Φ b x) = Z.Φ s x by rw [← Z.group,sub_add_cancel]] at hi
    apply hi
    intro z hz'
    rw [← Z.group]
    apply hh
    rw [mem_ball,Real.dist_eq,add_sub_assoc]
    rw [abs_sub_comm] at hz'
    exact (abs_add_le _ _).trans_lt (by linarith only [hb,hz'])
  have hi : Icc (0:ℝ) t ⊆ D := IsPreconnected.subset_left_of_subset_union
    hd isOpen_interior (disjoint_compl_right.mono_right interior_subset)
    (fun s hs => or_iff_not_imp_left.mpr (h s hs))
    ⟨0,left_mem_Icc.mpr ht,by simpa [D,Z.identity] using hx⟩ isPreconnected_Icc
  exact hi (right_mem_Icc.mpr ht)

end SingleControl.Reversal
