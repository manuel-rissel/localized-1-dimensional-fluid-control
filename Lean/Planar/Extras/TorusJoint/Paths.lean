module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedEvolution
public import Planar.Extras.TorusJoint.Shift
public import Planar.Extras.TorusJoint.Limits

/-!
# Joint dependence on the starting time and the strong initial state

Use the same reference horizon for every translated smooth drive. Its
order-`m-1` integral bound is independent of the start. At order one the
stability estimate uses the time integral at order two, so no uniform
spatial bound on the drive is needed.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusJoint

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev ControlFoundations
open PhysicalForcedReference
open ControlFoundations.ForcedEvolution
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000

variable {m : ℕ} {ν T : ℝ} {F : ℕ → Family}

/-- Common phase and dissipation bounds on all translated smooth paths
with initial data in a ball, once the force index is sufficiently large. -/
theorem shifted_bounds (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hc : ForceCauchy m (T+T) F) (M : ℝ) :
    ∃ D : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ Icc 0 T, ∀ v : Reference ν T,
      v.force = ForceCost.shift a (F n) →
      ‖realize m (v.state 0)‖ ≤ M → BoundedPath m D v := by
  obtain ⟨B, N, hN⟩ := hc.bounded_tail
  obtain ⟨D, _, hD⟩ := ForcedHighBounds.high_bounds m hm (T := T) hν (M ^ 2) B
  refine ⟨D, N, ?_⟩
  intro n hn a ha v hv hx
  apply hD v 0 ⟨le_rfl, hT.le⟩ (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [hv]
  have hi : IntegrableOn (fun t => ‖realize (m-1) (field (F n) t)‖ ^ 2) (Icc 0 (T+T)) :=
    ((field_contDiff (F n) (m-1)).continuous.norm.pow 2).integrableOn_Icc
  exact (ForceCost.shift_le hi (fun _ => sq_nonneg _) ha.1 hT.le
    (add_le_add_left ha.2 T)).trans (hN n hn)

/-- Stability simultaneously in the shift and in the initial state.
The path metric is the supremum over the full interval. -/
theorem shifted_stability (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hc : ForceCauchy m (T+T) F) (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      dist a b < δ → ∀ u v : Reference ν T,
      u.force = ForceCost.shift a (F n) → v.force = ForceCost.shift b (F n) →
      ‖realize m (u.state 0)‖ ≤ M → ‖realize m (v.state 0)‖ ≤ M →
      dist (realize m (u.state 0)) (realize m (v.state 0)) < δ →
      dist (path m u) (path m v) ≤ ε := by
  obtain ⟨D, N, hN⟩ := shifted_bounds hm hν hT hc M
  obtain ⟨ρ, hρ, hstable⟩ := stable_bounded hm hν hT D hε
  obtain ⟨η, hη, K, hK⟩ := shift_control hT hc hρ
  refine ⟨min η ρ, lt_min hη hρ, max N K, ?_⟩
  intro n hn a ha b hb hab u v hu hv hx hy hxy
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hinit := lt_of_lt_of_le hxy (min_le_right η ρ)
  rw [dist_eq_norm] at hinit
  have hforce : (∫ t in Icc 0 T, ForcedHighCauchy.forceDiff m u v t) < ρ := by
    unfold ForcedHighCauchy.forceDiff
    rw [hu, hv]
    exact hK n hn₂ n hn₂ a ha b hb (hab.trans_le (min_le_left η ρ))
  have h := hstable u v (hN n hn₁ a ha u hu hx) (hN n hn₁ b hb v hv hy) hinit hforce
  apply (ContinuousMap.dist_le hε.le).mpr
  intro t
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (h t t.property).le

/-- Choose the limiting paths once on the product of starting times and
states. They are jointly continuous and retain smooth approximating
references for passage to the physical equation on any shorter interval. -/
theorem joint_paths (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hc : ForceCauchy m (T+T) F) :
    ∃ E : Icc (0 : ℝ) T → phase m → C(Icc (0 : ℝ) T, phase m),
      Continuous (fun p : Icc (0 : ℝ) T × phase m => E p.1 p.2) ∧
      ∀ s x, E s x ⟨0, le_rfl, hT.le⟩ = x ∧
        ∃ v : ℕ → Reference ν T, (∀ n, (v n).force = ForceCost.shift s.val (F n)) ∧
          Tendsto (fun n => path m (v n)) atTop (𝓝 (E s x)) := by
  let G (s : Icc (0 : ℝ) T) (n : ℕ) := ForceCost.shift s.val (F n)
  have hg (s : Icc (0 : ℝ) T) : ForceCauchy m T (G s) :=
    ForceCost.shift_cauchy hc s.property.1 hT.le (add_le_add_left s.property.2 T)
  choose v hv hx using fun p : Icc (0 : ℝ) T × phase m =>
    approximations m hν T (G p.1) p.2
  choose E he using fun p : Icc (0 : ℝ) T × phase m =>
    path_limit hm hν hT (hg p.1) (v p) (hv p) (x := p.2) (hx p)
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hinit (p : Icc (0 : ℝ) T × phase m) :
      Tendsto (fun n => path m (v p n) t₀) atTop (𝓝 p.2) :=
    tendsto_subtype_rng.mpr (hx p)
  refine ⟨fun s x => E (s, x), ?_, ?_⟩
  · change Continuous E
    apply continuous_of_stable_limits hinit he
    intro M ε hε
    obtain ⟨δ, hδ, N, hN⟩ := shifted_stability hm hν hT hc M ε hε
    refine ⟨δ, hδ, N, ?_⟩
    intro n hn p q hpq ha hb hd
    exact hN n hn p.1.val p.1.property q.1.val q.1.property hpq
      (v p n) (v q n) (hv p n) (hv q n) ha hb hd
  · intro s x
    refine ⟨?_, v (s, x), hv (s, x), he (s, x)⟩
    have ht : Tendsto (fun n => path m (v (s, x) n) t₀) atTop (𝓝 (E (s, x) t₀)) :=
      ((continuous_eval_const t₀).tendsto (E (s, x))).comp (he (s, x))
    exact tendsto_nhds_unique ht (hinit (s, x))

end Planar.Extras.TorusJoint
