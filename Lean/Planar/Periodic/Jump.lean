module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Families

/-!
# A terminal jump from a compact family

The final step of the terminal fluctuation argument in the topology where the jump is available.
The choice of the interval uses only continuity at the right endpoint.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set ControlFoundations.Families

theorem jump_at_endpoint {K X : Type} [TopologicalSpace K] [CompactSpace K]
    [PseudoMetricSpace X] (e : Evolution C(K,X)) {T : ℝ} (hT : 0 < T)
    (ht : T ≤ e.terminalTime) (w : ℝ → X) (hw : ContinuousOn w (Icc (T/2) T))
    (Z : C(K,X)) (h : e.Relates (ContinuousMap.const K (w T)) Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ Ioo (T/2) T, ∃ U : C(K,X),
      e.reaches a T (ContinuousMap.const K (w a)) U ∧ ∀ p, dist (U p) (Z p) < ε := by
  obtain ⟨δ,hδ,hr⟩ := h ε hε
  have hab := half_lt_self hT
  obtain ⟨η,hη,hclose⟩ := Metric.continuousWithinAt_iff.mp (hw T (right_mem_Icc.mpr hab.le)) δ hδ
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hab) (lt_min hη hδ))
  rw [lt_min_iff,lt_min_iff] at hd'
  have ha : T-d ∈ Ioo (T/2) T := ⟨by linarith,sub_lt_self _ hd⟩
  have hnear : dist (w (T-d)) (w T) < δ := by
    apply hclose (Ioo_subset_Icc_self ha)
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd]
    exact hd'.2.1
  have hc : dist (ContinuousMap.const K (w (T-d))) (ContinuousMap.const K (w T)) < δ :=
    (ContinuousMap.dist_lt_iff hδ).mpr fun _ => hnear
  obtain ⟨U,hu,he⟩ := hr (T-d) T ((half_pos hT).trans ha.1).le ht ha.2
    (by linarith) _ hc
  exact ⟨T-d,ha,U,hu,(ContinuousMap.dist_lt_iff hε).mp he⟩

end Planar.Periodic
