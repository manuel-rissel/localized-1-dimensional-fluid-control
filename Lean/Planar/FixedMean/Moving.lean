module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Families
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Tactic.Abel

/-! # Uniform rapid changes in moving coordinates

The two ends of an interval use *different* translations. The left ends
need not converge. Compactness of the range gives uniformity there, while
uniform continuity controls the change from the left to the right end.
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Metric Filter ControlFoundations.Families
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] (e : Evolution X)

def moving (m : ℝ → X) : Evolution X where
  terminalTime := e.terminalTime
  reaches a b u v := e.reaches a b (u + m a) (v + m b)
  concatenate := fun h k => e.concatenate h k
  endpoint := by
    intro a b ha hb hab u
    obtain ⟨v,hv⟩ := e.endpoint a b ha hb hab (u + m a)
    exact ⟨v - m b,by rwa [sub_add_cancel]⟩

private theorem uniform_add {d : X} (h : ∀ u, e.Relates u (u+d))
    {s : Set X} (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ s, ∀ a b, 0 ≤ a → b ≤ e.terminalTime → a < b → b-a < δ →
      ∀ v, dist v u < δ → ∃ w, e.reaches a b v w ∧ dist w (u+d) < ε := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ h => h.elim⟩
  · intro _ _ hsub ih
    obtain ⟨r,hr,H⟩ := ih
    exact ⟨r,hr,fun u hu => H u (hsub hu)⟩
  · intro _ _ hs ht
    obtain ⟨r,hr,H⟩ := hs
    obtain ⟨q,hq,J⟩ := ht
    refine ⟨min r q,lt_min hr hq,?_⟩
    intro u hu a b ha hb hab hl v hv
    rcases hu with hu | hu
    · exact H u hu a b ha hb hab (lt_min_iff.mp hl).1 v (lt_min_iff.mp hv).1
    · exact J u hu a b ha hb hab (lt_min_iff.mp hl).2 v (lt_min_iff.mp hv).2
  · intro u _
    obtain ⟨r,hr,H⟩ := h u (ε/2) (half_pos hε)
    refine ⟨ball u (min (r/2) (ε/2)),mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ (lt_min (half_pos hr) (half_pos hε))),r/2,half_pos hr,?_⟩
    intro x hx a b ha hb hab hl v hv
    obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp (mem_ball.mp hx)
    obtain ⟨w,hw,hw'⟩ := H a b ha hb hab (hl.trans (half_lt_self hr)) v
      ((dist_triangle v x u).trans_lt (by linarith))
    refine ⟨w,hw,(dist_triangle w (u+d) (x+d)).trans_lt ?_⟩
    rw [dist_add_right,dist_comm u x]
    linarith

theorem moving_relates {m : ℝ → X} (hm : ContinuousOn m (Icc 0 e.terminalTime))
    {d : X} (h : ∀ u, e.Relates u (u+d)) (u : X) :
    (moving e m).Relates u (u+d) := by
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := uniform_add e h (isCompact_Icc.image_of_continuousOn
    (continuousOn_const.add hm : ContinuousOn (fun t => u + m t) _)) (half_pos hε)
  obtain ⟨r,hr,Hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hm) (ε/2) (half_pos hε)
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro a b ha hb hab hl v hv
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl
  have ha' : a ∈ Icc 0 e.terminalTime := ⟨ha,hab.le.trans hb⟩
  have hb' : b ∈ Icc 0 e.terminalTime := ⟨ha.trans hab.le,hb⟩
  have hdiff : dist (m a) (m b) < ε/2 := Hr a ha' b hb' (by
    rwa [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hab)])
  obtain ⟨w,hw,hw'⟩ := H (u + m a) ⟨a,ha',rfl⟩ a b ha hb hab hl₁ (v + m a)
    (by rw [dist_add_right]; exact (lt_min_iff.mp hv).1)
  refine ⟨w - m b,?_,?_⟩
  · change e.reaches _ _ _ (w - m b + m b)
    rwa [sub_add_cancel]
  rw [← dist_add_right (w - m b) (u+d) (m b),sub_add_cancel]
  refine (dist_triangle w (u + m a + d) _).trans_lt ?_
  rw [add_right_comm u (m a),dist_add_left]
  rw [add_right_comm u (m a)] at hw'
  linarith

theorem increment_tendsto {m : ℝ → X} (hm : ContinuousOn m (Icc 0 e.terminalTime))
    {a b : ℕ → ℝ} (hab : ∀ n, 0 ≤ a n ∧ b n ≤ e.terminalTime ∧ a n < b n)
    (ht : Tendsto (fun n => b n - a n) atTop (𝓝 0)) :
    Tendsto (fun n => m (b n) - m (a n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hm) ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with n hn
  obtain ⟨ha,hb,hl⟩ := hab n
  rw [dist_zero_right,← dist_eq_norm]
  apply H _ ⟨ha.trans hl.le,hb⟩ _ ⟨ha,hl.le.trans hb⟩
  rwa [Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]

end Planar.FixedMean
