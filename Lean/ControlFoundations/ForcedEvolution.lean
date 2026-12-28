module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedPhase
public import ControlFoundations.OrderOneEstimate
public import ControlFoundations.ForcedHighBounds
public import FlowAnalysis.ConstructedStandardEvolution

@[expose] public section

/-!
# Continuous solution paths for a fixed Cauchy sequence of forces

The initial state belongs to the closure of the smooth solenoidal
velocities in Hᵐ. The smooth solutions converge in the uniform topology
on paths. On bounded sets of initial data the modulus of continuity is
uniform in the tail of the approximating force sequence.
-/

noncomputable section

namespace ControlFoundations.ForcedEvolution

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalPhaseSpace
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {m : ℕ} {ν T : ℝ} {F : ℕ → Family}

theorem phase_complete (m : ℕ) : CompleteSpace (phase m) := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg _)
  let : IsClosed (phase m : Set (Sobolev (m : ℝ))) :=
    (smoothStates m).isClosed_topologicalClosure
  exact IsClosed.completeSpace_coe

/-- Every smooth solution defines an actual continuous path in the closed space. -/
def path (m : ℕ) (v : Reference ν T) : C(Icc (0 : ℝ) T, phase m) :=
  ⟨fun t => ⟨realize m (v.state t), (smoothStates m).le_topologicalClosure
    (v.state_mem_smoothStates m t.property)⟩,
   (continuousOn_iff_continuous_domRestrict.mp (v.state_continuousOn m)).subtype_mk _⟩

@[simp] theorem path_apply (m : ℕ) (v : Reference ν T) (t : Icc (0 : ℝ) T) :
    (path m v t).val = realize m (v.state t) := rfl

theorem ForceCauchy.bounded_tail (hf : ForceCauchy m T F) :
    ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in Icc (0 : ℝ) T, ‖realize (m-1) (field (F n) t)‖ ^ 2) ≤ B := by
  obtain ⟨N,hN⟩ := hf 1 zero_lt_one
  let g (n : ℕ) := fun t => realize (m-1) (field (F n) t)
  have hc (n : ℕ) : Continuous (g n) := (field_contDiff (F n) (m-1)).continuous
  have hi (n : ℕ) : IntegrableOn (fun t => ‖g n t‖ ^ 2) (Icc 0 T) :=
    ((hc n).norm.pow 2).integrableOn_Icc
  refine ⟨2 * (1 + (∫ t in Icc (0 : ℝ) T, ‖g N t‖ ^ 2)), N, ?_⟩
  intro n hn
  have hd : IntegrableOn (fun t => ‖g n t - g N t‖ ^ 2) (Icc 0 T) :=
    (((hc n).sub (hc N)).norm.pow 2).integrableOn_Icc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (hN n hn N le_rfl).le le_rfl) zero_le_two)
  rw [← integral_add hd (hi N), ← integral_const_mul]
  apply integral_mono (hi n) ((hd.add (hi N)).const_mul _)
  intro s
  change ‖g n s‖ ^ 2 ≤ 2 * (‖g n s - g N s‖ ^ 2 + ‖g N s‖ ^ 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (g n s) (g N s)) 2
  nlinarith only [h, sq_nonneg (‖g n s - g N s‖ - ‖g N s‖)]

/-- The common bound on a smooth solution controls both the supremum
at the phase order and the integral one derivative higher. -/
def BoundedPath (m : ℕ) (D : ℝ) (u : Reference ν T) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ‖realize m (u.state t)‖ ^ 2 ≤ D) ∧
  (∫ s in Icc (0 : ℝ) T, ‖realize (m+1) (u.state s)‖ ^ 2) ≤ D

/-- At order one the integrated H² estimate replaces a uniform H²
bound. The modulus is uniform over both solutions and their drives. -/
theorem stable_bounded (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T) (D : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ u v : Reference ν T, BoundedPath m D u → BoundedPath m D v →
      ‖realize m (u.state 0) - realize m (v.state 0)‖ < ρ →
      (∫ s in Icc (0 : ℝ) T, ForcedHighCauchy.forceDiff m u v s) < ρ →
      ∀ t ∈ Icc (0 : ℝ) T, ‖realize m (u.state t) - realize m (v.state t)‖ < ε := by
  by_cases he : m = 1
  · subst m
    obtain ⟨ρ,hρ,h⟩ := Planar.Periodic.OrderOne.stable (T := T) (M := D) hν hε
    exact ⟨ρ,hρ,fun u v hu hv => h ⟨le_rfl,hT.le⟩ u v hu.2 hv.2⟩
  obtain ⟨ρ,hρ,h⟩ := ForcedHighCauchy.stable m (by omega) (T := T) (M := Real.sqrt D) hν hε
  exact ⟨ρ,hρ,fun u v hu hv => h ⟨le_rfl,hT.le⟩ u v
    (fun t ht => Real.le_sqrt_of_sq_le (hu.1 t ht))
    (fun t ht => Real.le_sqrt_of_sq_le (hv.1 t ht))⟩

/-- A single radius controls the full path distance, on the whole ball
of initial data and for every pair of sufficiently late force indices. -/
theorem stable_tail (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy m T F) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ u v : Reference ν T,
      u.force = F n → v.force = F k →
      ‖realize m (u.state 0)‖ ≤ M → ‖realize m (v.state 0)‖ ≤ M →
      dist (realize m (u.state 0)) (realize m (v.state 0)) < ρ →
      dist (path m u) (path m v) ≤ ε := by
  obtain ⟨B, N, hN⟩ := hf.bounded_tail
  obtain ⟨D, _, hD⟩ := ForcedHighBounds.high_bounds m (by omega) (T := T) hν (M ^ 2) B
  have hbound (n : ℕ) (hn : N ≤ n) (v : Reference ν T) (hv : v.force = F n)
      (hv₀ : ‖realize m (v.state 0)‖ ≤ M) : BoundedPath m D v :=
    hD v 0 ⟨le_rfl, hT.le⟩ (pow_le_pow_left₀ (norm_nonneg _) hv₀ 2)
      (by rw [hv]; exact hN n hn)
  obtain ⟨ρ,hρ,h⟩ := stable_bounded hm hν hT D hε
  obtain ⟨K,hK⟩ := hf ρ hρ
  refine ⟨ρ,hρ,max N K,?_⟩
  intro n hn k hk u v hu hv hx hy hxy
  rw [dist_eq_norm] at hxy
  have hd := h u v
    (hbound n ((le_max_left _ _).trans hn) u hu hx)
    (hbound k ((le_max_left _ _).trans hk) v hv hy) hxy
    (by unfold ForcedHighCauchy.forceDiff; rw [hu,hv]
        exact hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk))
  apply (ContinuousMap.dist_le hε.le).mpr
  intro t
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (hd t t.property).le

theorem approximations (m : ℕ) (hν : 0 < ν) (T : ℝ) (F : ℕ → Family) (x : phase m) :
    ∃ v : ℕ → Reference ν T, (∀ n, (v n).force = F n) ∧
      Tendsto (fun n => realize m ((v n).state 0)) atTop (𝓝 x.val) := by
  have hx : x.val ∈ closure (smoothStates m : Set (Sobolev (m : ℝ))) := x.property
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose w hw hw' using (fun n => (mem_smoothStates_iff m (y n)).mp (hy n))
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  refine ⟨fun n => D.reference (w n) (hw n) (F n) T, fun _ => rfl, ?_⟩
  simpa only [SmoothForcedEvolution.Data.realize_reference_initial, hw'] using ht

theorem path_limit (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy m T F) (v : ℕ → Reference ν T) (hv : ∀ n, (v n).force = F n)
    {x : phase m} (hx : Tendsto (fun n => realize m ((v n).state 0)) atTop (𝓝 x.val)) :
    ∃ p : C(Icc (0 : ℝ) T, phase m), Tendsto (fun n => path m (v n)) atTop (𝓝 p) := by
  let : CompleteSpace (phase m) := phase_complete m
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨ρ,hρ,N,hN⟩ := stable_tail hm hν hT hf (‖x.val‖ + 1) (half_pos hε)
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
theorem uniform_on_ball (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hf : ForceCauchy m T F) (v : phase m → ℕ → Reference ν T)
    (hv : ∀ x n, (v x n).force = F n)
    (hx : ∀ x, Tendsto (fun n => realize m ((v x n).state 0)) atTop (𝓝 x.val))
    (E : phase m → C(Icc (0 : ℝ) T, phase m))
    (he : ∀ x, Tendsto (fun n => path m (v x n)) atTop (𝓝 (E x))) (M : ℝ) :
    UniformContinuousOn E (Metric.ball 0 M) := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨ρ,hρ,N,hN⟩ := stable_tail hm hν hT hf M (half_pos hε)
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
theorem exists_flow (m : ℕ) (hm : 1 ≤ m) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (F : ℕ → Family) (hf : ForceCauchy m T F) :
    ∃ E : C(phase m, C(Icc (0 : ℝ) T, phase m)), ∀ x : phase m,
      E x ⟨0,le_rfl,hT.le⟩ = x ∧ ∃ v : ℕ → Reference ν T,
      (∀ n, (v n).force = F n) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ t : Icc (0 : ℝ) T, ‖realize m ((v n).state t) - (E x t).val‖ < ε := by
  choose v hv hx using approximations m hν T F
  choose E he using fun x => path_limit hm hν hT hf (v x) (hv x) (x := x) (hx x)
  have hc : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro x
    have h := uniform_on_ball hm hν hT hf v hv hx E he (‖x‖ + 1)
    exact h.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  refine ⟨⟨E, hc⟩, ?_⟩
  intro x
  have hp (t : Icc (0 : ℝ) T) :
      Tendsto (fun n => realize m ((v x n).state t)) atTop (𝓝 (E x t).val) := by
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

/-- Joint continuity and hence uniform continuity on compact parameter sets. -/
theorem joint_continuous (E : C(phase m, C(Icc (0 : ℝ) T, phase m))) :
    Continuous (fun z : phase m × Icc (0 : ℝ) T => E z.1 z.2) :=
  (E.continuous.comp continuous_fst).eval continuous_snd

theorem uniform_on_compact (E : C(phase m, C(Icc (0 : ℝ) T, phase m)))
    {K : Set (phase m)} (hK : IsCompact K) :
    UniformContinuousOn (fun z : phase m × Icc (0 : ℝ) T => E z.1 z.2)
      (K ×ˢ Set.univ) :=
  (hK.prod isCompact_univ).uniformContinuousOn_of_continuous (joint_continuous E).continuousOn

end ControlFoundations.ForcedEvolution
