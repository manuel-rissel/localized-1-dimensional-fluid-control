module
public import SingleControl.SignedEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Wall-point endpoint margins and a local barrier on the physical scale -/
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


/-- Only wall points require a quantitative endpoint margin. -/
def EndClear (m : Cut.OutwardLift p Y) (k : ℝ) : Prop :=
  0 < k ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) d, x ∈ frontier Ω →
    k*d ≤ dist x (c.ξ 0) ∧ k*d ≤ dist x (c.ξ c.L)

variable {V : Set Plane} {k : ℝ}

theorem Ends.uniform (hv : Ends c V) :
    ∃ N, Ends c N ∧ ∃ d > 0, ∀ x ∈ N, ball x d ⊆ V := by
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp (hv.op.mem_nhds hv.first)
  obtain ⟨s,hs,hf⟩ := Metric.mem_nhds_iff.mp (hv.op.mem_nhds hv.last)
  let l := min (d/2) (s/2)
  have hl : 0 < l := lt_min (half_pos hd) (half_pos hs)
  refine ⟨ball (c.ξ 0) l ∪ ball (c.ξ c.L) l,
    ⟨isOpen_ball.union isOpen_ball,Or.inl (mem_ball_self hl),Or.inr (mem_ball_self hl)⟩,
    l,hl,?_⟩
  intro x hx y hy
  have hm := mem_ball.mp hy
  rcases hx with hx|hx
  · exact he (mem_ball.mpr ((dist_triangle _ x _).trans_lt
      (by linarith [mem_ball.mp hx,show l ≤ d/2 from min_le_left _ _])))
  exact hf (mem_ball.mpr ((dist_triangle _ x _).trans_lt
    (by linarith [mem_ball.mp hx,show l ≤ s/2 from min_le_right _ _])))

theorem EndClear.barrier (hc : EndClear m k) (dom : Domain Ω Γ)
    (hA : 0 < A) (hr : 0 < r) (hk : 4*r ≤ k) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) (A*h), x ∉ inlet c →
      ∃ D, Barrier Ω (ball x (3*(r*A)*h)) D ∧ inlet c ⊆ D ∧ x ∉ D := by
  have hv : Tendsto (fun h => A*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Continuous (fun h : ℝ => A*h) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hA hh
  filter_upwards [hv.eventually hc.2,eventually_small] with h ht hh
  intro x hx hn
  by_cases he : x ∈ frontier Ω
  · obtain ⟨hl,hu⟩ := ht x hx he
    have h₁ := mul_le_mul_of_nonneg_right hk (mul_pos hA hh.1).le
    have h₂ : 0 < r*A*h := mul_pos (mul_pos hr hA) hh.1
    refine ⟨inlet c,inlet_barrier dom p isOpen_ball ?_ ?_,Subset.rfl,hn⟩
    · rw [mem_ball,dist_comm]; nlinarith
    · rw [mem_ball,dist_comm]; nlinarith
  exact ⟨frontier Ω,wall_barrier _ isOpen_ball,inlet_on_wall dom c,he⟩

end SingleControl.Signed
