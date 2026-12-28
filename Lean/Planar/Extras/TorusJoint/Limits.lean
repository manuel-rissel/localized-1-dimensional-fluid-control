module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Passing a uniform stability estimate to a limit of paths

The initial approximations are allowed to depend on both parameters.
Pointwise convergence of the approximating data and of the paths suffices.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open Set Filter
open scoped Topology

/-- A common modulus for all sufficiently late approximations on each
bounded initial ball yields joint continuity of the limiting map. -/
theorem continuous_of_stable_limits {A X Y : Type*} [MetricSpace A] [NormedAddCommGroup X]
    [MetricSpace Y] {E : A × X → Y} {data : A × X → ℕ → X} {z : A × X → ℕ → Y}
    (hx : ∀ p, Tendsto (data p) atTop (𝓝 p.2))
    (hz : ∀ p, Tendsto (z p) atTop (𝓝 (E p)))
    (hs : ∀ M ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p q : A × X,
      dist p.1 q.1 < δ → ‖data p n‖ ≤ M → ‖data q n‖ ≤ M →
      dist (data p n) (data q n) < δ → dist (z p n) (z q n) ≤ ε) :
    Continuous E := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := ‖p.2‖ + 1
  have hp : ‖p.2‖ < M := lt_add_one _
  obtain ⟨δ, hδ, N, hN⟩ := hs M (ε / 2) (half_pos hε)
  have hm : ∀ᶠ q : A × X in 𝓝 p, ‖q.2‖ < M :=
    (continuous_snd.norm.tendsto p).eventually (gt_mem_nhds hp)
  filter_upwards [hm, Metric.ball_mem_nhds p hδ] with q hq hdist
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
  refine lt_of_le_of_lt (le_of_tendsto ((hz q).dist (hz p)) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N, (hx q).norm.eventually (gt_mem_nhds hq),
    (hx p).norm.eventually (gt_mem_nhds hp),
    ((hx q).dist (hx p)).eventually (gt_mem_nhds hdist.2)] with n hn hq' hp' hd
  exact hN n hn q p hdist.1 hq'.le hp'.le hd

end Planar.Extras.TorusJoint
