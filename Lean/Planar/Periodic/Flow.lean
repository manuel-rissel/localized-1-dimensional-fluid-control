module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Strong
public import ControlFoundations.ForcedEvolution
public import ControlFoundations.ForcedFlowPhysical
public import ControlFoundations.ForcedEnstrophy

/-!
# Free order-one evolution on each subinterval

For a fixed real space-time L² drive the solution operator is continuous
from the closed H¹ phase space into the continuous H¹ paths. Its evaluation
therefore gives a continuous endpoint on every translated subinterval.
This supplies the free part of the evolution for fixed-mean control.

The construction adapts ControlFoundations.ForcedEvolution and
ControlFoundations.ForcedFlowPhysical (Apache-2.0), using the order-one stability
estimate with an integrated enstrophy bound.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic.OrderOne

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev ControlFoundations
open ControlFoundations.ForcedEvolution (phase ForceCauchy path phase_complete approximations)
open PhysicalForcedReference PhysicalPhaseSpace
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {F : ℕ → Family}

/-- A single radius controls the full path distance, on the whole ball
of initial data and for every pair of sufficiently late force indices. -/
theorem stable_tail (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy 1 T F) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ u v : Reference ν T,
      u.force = F n → v.force = F k →
      ‖realize 1 (u.state 0)‖ ≤ M → ‖realize 1 (v.state 0)‖ ≤ M →
      dist (realize 1 (u.state 0)) (realize 1 (v.state 0)) < ρ →
      dist (path 1 u) (path 1 v) ≤ ε := by
  obtain ⟨B, N, hN⟩ := hf.bounded_tail
  obtain ⟨D, _, hD⟩ := ForcedEnstrophy.h1_bounds (T := T) hν (M ^ 2) B
  have hbound (n : ℕ) (hn : N ≤ n) (v : Reference ν T) (hv : v.force = F n)
      (hv₀ : ‖realize 1 (v.state 0)‖ ≤ M) :
      (∫ s in Icc 0 T, ‖realize 2 (v.state s)‖ ^ 2) ≤ D :=
    (hD v 0 ⟨le_rfl, hT.le⟩ (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2)
      (by rw [hv]; exact hN n hn)).2
  obtain ⟨ρ,hρ,h⟩ := stable (T := T) (M := D) hν hε
  obtain ⟨K,hK⟩ := hf ρ hρ
  refine ⟨ρ,hρ,max N K,?_⟩
  intro n hn k hk u v hu hv hx hy hxy
  rw [dist_eq_norm] at hxy
  have hd := h (a := 0) ⟨le_rfl,hT.le⟩ u v
    (hbound n ((le_max_left _ _).trans hn) u hu hx)
    (hbound k ((le_max_left _ _).trans hk) v hv hy) hxy
    (by unfold ForcedHighCauchy.forceDiff; rw [hu,hv]
        exact hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk))
  apply (ContinuousMap.dist_le hε.le).mpr
  intro t
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (hd t t.property).le

theorem path_limit (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy 1 T F) (v : ℕ → Reference ν T) (hv : ∀ n, (v n).force = F n)
    {x : phase 1} (hx : Tendsto (fun n => realize 1 ((v n).state 0)) atTop (𝓝 x.val)) :
    ∃ p : C(Icc (0 : ℝ) T, phase 1), Tendsto (fun n => path 1 (v n)) atTop (𝓝 p) := by
  let : CompleteSpace (phase 1) := phase_complete 1
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨ρ,hρ,N,hN⟩ := stable_tail hν hT hf (‖x.val‖ + 1) (half_pos hε)
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ρ hρ
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hx.norm.eventually
    (gt_mem_nhds (show ‖x.val‖ < ‖x.val‖ + 1 by linarith)))
  refine ⟨max N (max K L),?_⟩
  intro n hn k hk
  rcases max_le_iff.mp hn with ⟨hn,hn'⟩
  rcases max_le_iff.mp hk with ⟨hk,hk'⟩
  rcases max_le_iff.mp hn' with ⟨hnK,hnL⟩
  rcases max_le_iff.mp hk' with ⟨hkK,hkL⟩
  exact (hN n hn k hk (v n) (v k) (hv n) (hv k) (hL n hnL).le
    (hL k hkL).le (hK n hnK k hkK)).trans_lt (half_lt_self hε)

/-- Continuity in the initial state is uniform on every bounded ball,
with the distance between paths measured uniformly in time. -/
theorem uniform_on_ball (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy 1 T F) (v : phase 1 → ℕ → Reference ν T)
    (hv : ∀ x n, (v x n).force = F n)
    (hx : ∀ x, Tendsto (fun n => realize 1 ((v x n).state 0)) atTop (𝓝 x.val))
    (E : phase 1 → C(Icc (0 : ℝ) T, phase 1))
    (he : ∀ x, Tendsto (fun n => path 1 (v x n)) atTop (𝓝 (E x))) (M : ℝ) :
    UniformContinuousOn E (Metric.ball 0 M) := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨ρ,hρ,N,hN⟩ := stable_tail hν hT hf M (half_pos hε)
  refine ⟨ρ,hρ,?_⟩
  intro x hxm y hym hxy
  rw [Metric.mem_ball, dist_zero_right] at hxm hym
  change ‖x.val‖ < M at hxm
  change ‖y.val‖ < M at hym
  rw [Subtype.dist_eq] at hxy
  refine lt_of_le_of_lt (le_of_tendsto ((he x).dist (he y)) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N, (hx x).norm.eventually (gt_mem_nhds hxm),
    (hx y).norm.eventually (gt_mem_nhds hym),
    ((hx x).dist (hx y)).eventually (gt_mem_nhds hxy)] with n hn hn₁ hn₂ hn₃
  exact hN n hn n hn (v x n) (v y n) (hv x n) (hv y n) hn₁.le hn₂.le hn₃

/-- A continuous map into the uniform space of continuous paths. The
same force sequence works simultaneously for all initial states. -/
theorem exists_flow {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (F : ℕ → Family) (hf : ForceCauchy 1 T F) :
    ∃ E : C(phase 1, C(Icc (0 : ℝ) T, phase 1)), ∀ x : phase 1,
      E x ⟨0,le_rfl,hT.le⟩ = x ∧ ∃ v : ℕ → Reference ν T,
      (∀ n, (v n).force = F n) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ t : Icc (0 : ℝ) T, ‖realize 1 ((v n).state t) - (E x t).val‖ < ε := by
  choose v hv hx using approximations 1 hν T F
  choose E he using fun x => path_limit hν hT hf (v x) (hv x) (x := x) (hx x)
  have hc : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro x
    have h := uniform_on_ball hν hT hf v hv hx E he (‖x‖ + 1)
    exact h.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  refine ⟨⟨E, hc⟩, ?_⟩
  intro x
  have hp (t : Icc (0 : ℝ) T) :
      Tendsto (fun n => realize 1 ((v x n).state t)) atTop (𝓝 (E x t).val) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (he x) ε hε] with n hn
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hn
  refine ⟨Subtype.ext (tendsto_nhds_unique (hp ⟨0,le_rfl,hT.le⟩) (hx x)), v x, hv x, ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (he x) ε hε
  refine ⟨N,?_⟩
  intro n hn t
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt (hN n hn)

open ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization)
open ControlFoundations.EnergyApproximation (memLp_data)

variable {f : ℝ → L2}

/-- Uniform convergence in the closed phase gives physical solutions
with the prescribed force, for all initial points simultaneously. -/
theorem physical_flow (hν : 0 < ν) (hT : 0 < T) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ E : C(phase 1, C(Icc (0 : ℝ) T, phase 1)),
      ∀ x : phase 1, ∃ u, Solution ν T (realization 1 x.val) f u ∧
        ∀ t : Icc (0:ℝ) T, u t = realization 1 (E x t).val := by
  have hx : Velocity (SobolevObservations.forget 0 (0 : SobolevObservations.H 0)) := (V 0).zero_mem
  obtain ⟨_,_,⟨d⟩⟩ := order_one_data hν hT hx hf hr
  let F := fun n => (d.v n).force
  obtain ⟨E,hE⟩ := exists_flow (div_pos hν (sq_pos_of_pos period_pos)) hT F d.cauchy
  exact ⟨E,fun x => ForcedEvolution.solution_path 1 hν hT (memLp_data hf) F d.drives x
    (E x) (hE x)⟩

theorem free_endpoint (hν : 0 < ν) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ForcedReach.FreeEndpoint 1 ν T f := by
  intro a b ha hb hab
  have hd := sub_pos.mpr hab
  have hend : a + (b-a) ≤ T := by rw [show a + (b-a) = b by abel]; exact hb
  have hf' := ForceCost.shift_mem hf ha hend
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc a (a+(b-a)) ⊆ Icc 0 T from Icc_subset_Icc ha hend)
  have hr' : ∀ᵐ t ∂volume.restrict (Icc 0 (b-a)), IsReal (f (a+t)) :=
    (ForceCost.translate a (b-a)).quasiMeasurePreserving.ae (hr.filter_mono (ae_mono hμ))
  obtain ⟨E,hE⟩ := physical_flow hν hd hf' hr'
  let t : Icc (0 : ℝ) (b-a) := ⟨b-a,hd.le,le_rfl⟩
  refine ⟨⟨fun x => E x t, E.continuous.eval continuous_const⟩, ?_⟩
  intro x
  obtain ⟨u,hu,he⟩ := hE x
  exact ⟨u,hu,he t⟩

end Planar.Periodic.OrderOne
