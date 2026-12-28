module
public import SingleControl.CollarExecution
public import SingleControl.PulseJumpMotion
import Boundary.Observations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An inverse bound for the waves implies coverage of interior points -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

variable {M N α : ℝ} {w : Wall L U} {A₁ A₂ : List (Action w f Ω)}
    {P : Coeff I} {b₀ : ↥F → ℝ}


theorem ball_inside (hx : x ∈ Ω) (hd : r < infDist x (frontier Ω)) : closedBall x r ⊆ Ω := by
  by_cases hΩ : Ω = univ
  · rw [hΩ]; exact subset_univ _
  obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hΩ
  intro y hy
  by_contra hn
  have hi := @infDist_le_dist_of_mem _ _ Ωᶜ x y hn
  rw [he,dist_comm x y] at hi
  exact (hd.trans_le (infDist_le_dist_of_mem hz)).not_ge (hi.trans (mem_closedBall.mp hy))

theorem waves_continuous (A : List (Action w f Ω)) : Continuous (waves A) := by
  induction A with
  | nil => exact continuous_id
  | cons a A ih =>
    have h : Continuous (a.flow.Φ (-1)) :=
      a.flow.joint.continuous.comp (continuous_const.prodMk continuous_id)
    exact ih.comp h

/-- Apply the finite-dimensional fixed point theorem on a ball centered
at the initial particle. This avoids any need to estimate the forward
motion of a point that might fail to reach the cut. -/
theorem waves_ball (hr : 0 ≤ r)
    (hb : ∀ y ∈ closedBall x r, dist (waves A₁.reverse y) y ≤ r) :
    forward_waves A₁ x ∈ closedBall x r := by
  let B := ↥(closedBall (0:Plane) r)
  let D : C(B,Plane) := ⟨fun z => waves A₁.reverse (z+x) - x,
    ((waves_continuous _).comp (continuous_subtype_val.add continuous_const)).sub continuous_const⟩
  have hc (z : B) : (z:Plane) + x ∈ closedBall x r := by
    simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,add_sub_cancel_right] using z.property
  have he (z : B) : ‖(z:Plane) - D z‖ ≤ r := by
    rw [← dist_eq_norm,dist_comm]
    change dist (waves A₁.reverse (z+x) - x) (z:Plane) ≤ r
    rw [dist_sub_eq_dist_add_left]
    exact hb _ (hc z)
  obtain ⟨z,hz⟩ := ControlFoundations.Projection.zero_of_close_to_id hr D he
  have h : waves A₁.reverse (z+x) = x := sub_eq_zero.mp hz
  have h' := congrArg (forward_waves A₁) h
  rw [waves_right] at h'
  exact h' ▸ hc z

theorem waves_deep (hh : 0 < h) (hM : 0 ≤ M) (hr : r ∈ Ioc (0:ℝ) 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (r*h), Clear dom p A₁ P h T M y)
    (hb : closedBall x ((m.A+M)*h) ⊆ Ω) :
    forward_waves A₁ x ∈ Cut.initial m.flow Ω (r*h) := by
  have ha : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded x)
  have ht := mul_pos hr.1 hh
  have hd : closedBall x (M*h) ⊆ Cut.initial m.flow Ω (r*h) := by
    intro y hy u hu
    have hu' : u / (r*h) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 ht.le,(div_le_one ht).mpr hu.2⟩
    have he := short_dist m.flow r hh y hu'
    rw [shortPath,mul_div_cancel₀ _ ht.ne',abs_of_pos hr.1] at he
    apply hb
    rw [mem_closedBall,add_mul]
    exact (dist_triangle _ y _).trans (add_le_add (he.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hr.2) hh.le)) (mem_closedBall.mp hy))
  apply hd
  exact waves_ball (mul_nonneg hM hh.le) (fun y hy =>
    (hc _ (show y ∈ Cut.initial m.flow (closure Ω) (r*h) from
      fun u hu => subset_closure (hd hy u hu))).back.1)

end SingleControl.Signed
