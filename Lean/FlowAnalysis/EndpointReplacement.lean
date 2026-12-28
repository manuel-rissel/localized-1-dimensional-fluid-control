module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Availability
public import FlowAnalysis.Padding
public import FlowAnalysis.Timestepping

@[expose] public section

/-!
# Exact-terminal-time replacement from finite splittings

Finite words, discrete error accumulation and final padding give
reachability at the prescribed terminal time `T`. The theorem assumes
the free evolution, the reachability relation, continuity and local
splitting estimates.
-/

namespace FlowAnalysis.EndpointReplacement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An ideal finite splitting: each entry first evolves freely for its duration
and then adds its jump. The entries are applied in their list order. -/
def splitMap (Φ : ℝ × V → V) : List (ℝ × V) → V → V
  | [] => id
  | (a, h) :: rest => fun x => splitMap Φ rest (Φ (a, x) + h)

/-- The sum of the unforced durations; ideal jumps cost no time. -/
def splitTime : List (ℝ × V) → ℝ
  | [] => 0
  | (a, _) :: rest => a + splitTime rest

/-- The literal list of free-flow and translation operations. -/
def splitOperations (Φ : ℝ × V → V) : List (ℝ × V) → List ((V → V) × ℝ)
  | [] => []
  | (a, h) :: rest => (fun x => Φ (a, x), a) ::
      (fun x => x + h, 0) :: splitOperations Φ rest

omit [NormedSpace ℝ V] in
theorem wordMap_splitOperations (Φ : ℝ × V → V) (steps : List (ℝ × V)) :
    Reachability.wordMap (splitOperations Φ steps) = splitMap Φ steps := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨a, h⟩
    simp only [splitOperations, Reachability.wordMap, splitMap, ih]
    rfl

omit [NormedSpace ℝ V] in
theorem wordTime_splitOperations (Φ : ℝ × V → V) (steps : List (ℝ × V)) :
    Reachability.wordTime (splitOperations Φ steps) = splitTime steps := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨a, h⟩
    simp only [splitOperations, Reachability.wordTime, splitTime, ih, zero_add]

theorem implements_unforced (S : Reachability V) (Φ : ℝ × V → V)
    (a : ℝ) (hflow : ∀ x ∈ S.smooth, S.reaches a x (Φ (a, x))) :
    S.Implements (fun x => Φ (a, x)) a := by
  intro x hx ε hε τ hτ
  refine ⟨a, le_rfl, by linarith, Φ (a, x), hflow x hx, ?_⟩
  simpa only [sub_self, norm_zero] using hε

/-- Every finite splitting with available jumps can be implemented with
arbitrary endpoint accuracy and arbitrarily small total time overhead. -/
theorem implements_splitting (S : Reachability V) (Φ : ℝ × V → V)
    (hflow : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ S.smooth, S.reaches a x (Φ (a, x)))
    (hcont : ∀ a : ℝ, 0 ≤ a → Continuous (fun x => Φ (a, x)))
    (steps : List (ℝ × V))
    (hsteps : ∀ step ∈ steps, 0 ≤ step.1 ∧ S.Available step.2) :
    S.Implements (splitMap Φ steps) (splitTime steps) := by
  have hop : ∀ op ∈ splitOperations Φ steps,
      S.Implements op.1 op.2 ∧ Continuous op.1 := by
    induction steps with
    | nil => simp [splitOperations]
    | cons step rest ih =>
      rcases step with ⟨a, h⟩
      have hfirst := hsteps (a, h) (by simp)
      have hrest : ∀ step ∈ rest, 0 ≤ step.1 ∧ S.Available step.2 :=
        fun step hs => hsteps step (by simp [hs])
      intro op hop
      simp only [splitOperations, List.mem_cons] at hop
      rcases hop with rfl | rfl | hop
      · exact ⟨implements_unforced S Φ a (hflow a hfirst.1), hcont a hfirst.1⟩
      · exact ⟨S.implements_translation hfirst.2, continuous_id.add continuous_const⟩
      · exact ih hrest op hop
  simpa only [wordMap_splitOperations, wordTime_splitOperations] using
    S.implements_word (splitOperations Φ steps) hop

/-- The full abstract fixed-time replacement implication. The hypothesis
`hsplit` asks only for finite *ideal splittings*, not controlled trajectories.
The theorem constructs an actually reachable endpoint at exactly `T`.

For Navier--Stokes, the remaining inputs are existence/concatenation embodied
by `S`, the stated continuity and free-flow properties, and convergence of the
ideal splitting scheme. The latter is treated quantitatively below. -/
theorem exact_time_replacement_of_splittings
    (S : Reachability V) (Φ : ℝ × V → V)
    (hflow : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ S.smooth, S.reaches a x (Φ (a, x)))
    (hcont : ∀ a : ℝ, 0 ≤ a → Continuous (fun x => Φ (a, x)))
    (v : ℝ → V) (v₀ : V) (hv₀ : v₀ ∈ S.smooth) (T : ℝ) (hT : 0 < T)
    (hjoint : ContinuousAt Φ (0, v T)) (hidentity : Φ (0, v T) = v T)
    (hv : ContinuousAt v T)
    (hsplit : ∀ L : ℝ, 0 < L → L < T → ∀ η : ℝ, 0 < η →
      ∃ steps : List (ℝ × V),
        (∀ step ∈ steps, 0 ≤ step.1 ∧ S.Available step.2) ∧
        splitTime steps = L ∧ ‖splitMap Φ steps v₀ - v L‖ < η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : V, S.reaches T v₀ y ∧ ‖y - v T‖ < ε := by
  obtain ⟨ρ, hρ, hρT, η, hη, hpad⟩ :=
    Padding.exists_padding_reserve Φ v T (v T) hT hjoint hidentity hv rfl ε hε
  obtain ⟨steps, hsteps, htime, happrox⟩ :=
    hsplit (T - ρ) (by linarith) (by linarith) (η / 2) (by positivity)
  have himpl := implements_splitting S Φ hflow hcont steps hsteps
  obtain ⟨t, htlo, hthi, y, hreach, hy⟩ :=
    himpl v₀ hv₀ (η / 2) (by positivity) (ρ / 2) (by positivity)
  rw [htime] at htlo hthi
  have hnear : ‖y - v (T - ρ)‖ < η := by
    calc
      ‖y - v (T - ρ)‖ ≤
          ‖y - splitMap Φ steps v₀‖ + ‖splitMap Φ steps v₀ - v (T - ρ)‖ := by
        simpa only [dist_eq_norm] using dist_triangle y (splitMap Φ steps v₀) (v (T - ρ))
      _ < η := by linarith
  have hb : 0 ≤ T - t := by linarith
  have hbρ : T - t ≤ ρ := by linarith
  refine ⟨Φ (T - t, y), ?_, hpad (T - t) hb hbρ y hnear⟩
  have hr := S.concatenate hreach
    (hflow (T - t) hb y (S.smooth_end hv₀ hreach))
  simpa only [add_sub_cancel] using hr

/-!
## Actual splitting recursion and quantitative convergence

The remaining hypotheses here are the one-step *reference defect* and the
free-flow stability estimate between the actual splitting state and the
reference state. Thus the scalar recurrence is derived, not assumed. In a PDE
application the hypotheses require uniform estimates on a bounded
neighborhood.
-/

/-- The actual recursion `x_(k+1)=Φ(Δ,x_k)+q_k`. -/
def splitIterate (Φ : ℝ × V → V) (Δ : ℝ) (q : ℕ → V) (x₀ : V) : ℕ → V
  | 0 => x₀
  | k + 1 => Φ (Δ, splitIterate Φ Δ q x₀ k) + q k

/-- A list of precisely the first `n` uniform splitting steps. -/
def uniformSteps (Δ : ℝ) (q : ℕ → V) : ℕ → List (ℝ × V)
  | 0 => []
  | n + 1 => uniformSteps Δ q n ++ [(Δ, q n)]

omit [NormedSpace ℝ V] in
theorem splitMap_append (Φ : ℝ × V → V) (s t : List (ℝ × V)) (x : V) :
    splitMap Φ (s ++ t) x = splitMap Φ t (splitMap Φ s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨a, h⟩
    simpa only [List.cons_append, splitMap] using ih (Φ (a, x) + h)

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
theorem splitTime_append (s t : List (ℝ × V)) :
    splitTime (s ++ t) = splitTime s + splitTime t := by
  induction s with
  | nil => simp [splitTime]
  | cons step rest ih =>
    rcases step with ⟨a, h⟩
    simp only [List.cons_append, splitTime, ih]
    ring

omit [NormedSpace ℝ V] in
theorem splitMap_uniformSteps (Φ : ℝ × V → V) (Δ : ℝ) (q : ℕ → V)
    (x₀ : V) (n : ℕ) :
    splitMap Φ (uniformSteps Δ q n) x₀ = splitIterate Φ Δ q x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformSteps, splitMap_append, splitMap, splitIterate, ih, id_eq]

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
theorem splitTime_uniformSteps (Δ : ℝ) (q : ℕ → V) (n : ℕ) :
    splitTime (uniformSteps Δ q n) = (n : ℝ) * Δ := by
  induction n with
  | zero => simp [uniformSteps, splitTime]
  | succ n ih =>
    simp only [uniformSteps, splitTime_append, splitTime, ih, add_zero,
      Nat.cast_add, Nat.cast_one]
    ring

theorem uniformSteps_available (S : Reachability V) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (q : ℕ → V) (n : ℕ) :
    (∀ k < n, S.Available (q k)) →
      ∀ step ∈ uniformSteps Δ q n, 0 ≤ step.1 ∧ S.Available step.2 := by
  induction n with
  | zero => simp [uniformSteps]
  | succ n ih =>
    intro hq step hs
    simp only [uniformSteps, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih (fun k hk => hq k (Nat.lt_succ_of_lt hk)) step hs
    · exact ⟨hΔ, hq n (Nat.lt_succ_self n)⟩

omit [NormedSpace ℝ V] in
/-- The norm-error recurrence follows from actual local defect and stability
inequalities for the two states at each step. -/
theorem splitting_error_recurrence
    (Φ : ℝ × V → V) (Δ : ℝ) (q : ℕ → V) (r : ℕ → V)
    (a b : ℝ) (k : ℕ)
    (hstable : ‖Φ (Δ, splitIterate Φ Δ q (r 0) k) - Φ (Δ, r k)‖ ≤
      a * ‖splitIterate Φ Δ q (r 0) k - r k‖)
    (hdefect : ‖(Φ (Δ, r k) + q k) - r (k + 1)‖ ≤ b) :
    ‖splitIterate Φ Δ q (r 0) (k + 1) - r (k + 1)‖ ≤
      a * ‖splitIterate Φ Δ q (r 0) k - r k‖ + b := by
  calc
    ‖splitIterate Φ Δ q (r 0) (k + 1) - r (k + 1)‖ ≤
        ‖splitIterate Φ Δ q (r 0) (k + 1) - (Φ (Δ, r k) + q k)‖ +
          ‖(Φ (Δ, r k) + q k) - r (k + 1)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (splitIterate Φ Δ q (r 0) (k + 1)) (Φ (Δ, r k) + q k) (r (k + 1))
    _ = ‖Φ (Δ, splitIterate Φ Δ q (r 0) k) - Φ (Δ, r k)‖ +
          ‖(Φ (Δ, r k) + q k) - r (k + 1)‖ := by
      simp only [splitIterate, add_sub_add_right_eq_sub]
    _ ≤ a * ‖splitIterate Φ Δ q (r 0) k - r k‖ + b := add_le_add hstable hdefect

omit [NormedSpace ℝ V] in
/-- Quantitative endpoint error for a uniform splitting of a reference path.
The right side is the global `O(1/n)` error. -/
theorem uniform_splitting_error
    (Φ : ℝ × V → V) (v : ℝ → V) (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (q : ℕ → V) (n : ℕ) (hn : 0 < n)
    (hstable : ∀ k < n,
      ‖Φ (L / (n : ℝ), splitIterate Φ (L / (n : ℝ)) q (v 0) k) -
        Φ (L / (n : ℝ), v ((k : ℝ) * (L / (n : ℝ))))‖ ≤
      Real.exp (C * (L / (n : ℝ))) *
        ‖splitIterate Φ (L / (n : ℝ)) q (v 0) k - v ((k : ℝ) * (L / (n : ℝ)))‖)
    (hdefect : ∀ k < n,
      ‖(Φ (L / (n : ℝ), v ((k : ℝ) * (L / (n : ℝ)))) + q k) -
        v (((k + 1 : ℕ) : ℝ) * (L / (n : ℝ)))‖ ≤ C * (L / (n : ℝ)) ^ 2) :
    ‖splitIterate Φ (L / (n : ℝ)) q (v 0) n - v L‖ ≤
      (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) := by
  let r : ℕ → V := fun k => v ((k : ℝ) * (L / (n : ℝ)))
  have hr₀ : r 0 = v 0 := by simp [r]
  have hrec : ∀ k < n,
      ‖splitIterate Φ (L / (n : ℝ)) q (v 0) (k + 1) - r (k + 1)‖ ≤
      Real.exp (C * (L / (n : ℝ))) *
        ‖splitIterate Φ (L / (n : ℝ)) q (v 0) k - r k‖ + C * (L / (n : ℝ)) ^ 2 := by
    intro k hk
    have hs := splitting_error_recurrence Φ (L / (n : ℝ)) q r
      (Real.exp (C * (L / (n : ℝ)))) (C * (L / (n : ℝ)) ^ 2) k
      (by simpa only [hr₀] using hstable k hk) (hdefect k hk)
    simpa only [hr₀] using hs
  have he := Timestepping.splitting_error_bound
    (fun k => ‖splitIterate Φ (L / (n : ℝ)) q (v 0) k - r k‖)
    C L hC hL (by simp [splitIterate, r]) n hn hrec
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hlast : (n : ℝ) * (L / (n : ℝ)) = L := by field_simp
  simpa only [r, hlast] using he

/-- The concrete analytic obligations for one uniform mesh. The increments
must be available, the unforced flow must be stable between each *actual*
splitting iterate and its reference state, and inserting the increment at the
reference state must have a quadratic one-step defect. No endpoint estimate
or controllability assertion is included in this predicate. -/
def MeshEstimates (S : Reachability V) (Φ : ℝ × V → V) (v : ℝ → V)
    (L C : ℝ) (n : ℕ) (q : ℕ → V) : Prop :=
  (∀ k < n, S.Available (q k)) ∧
  (∀ k < n,
    ‖Φ (L / (n : ℝ), splitIterate Φ (L / (n : ℝ)) q (v 0) k) -
      Φ (L / (n : ℝ), v ((k : ℝ) * (L / (n : ℝ))))‖ ≤
    Real.exp (C * (L / (n : ℝ))) *
      ‖splitIterate Φ (L / (n : ℝ)) q (v 0) k - v ((k : ℝ) * (L / (n : ℝ)))‖) ∧
  (∀ k < n,
    ‖(Φ (L / (n : ℝ), v ((k : ℝ) * (L / (n : ℝ)))) + q k) -
      v (((k + 1 : ℕ) : ℝ) * (L / (n : ℝ)))‖ ≤ C * (L / (n : ℝ)) ^ 2)

/-- Sufficiently fine meshes satisfying the actual local estimates produce
finite ideal splittings with arbitrarily small endpoint error. The number of
steps is chosen *after* the desired tolerance and the estimate constant. -/
theorem exists_splitting_of_local_estimates
    (S : Reachability V) (Φ : ℝ × V → V) (v : ℝ → V)
    (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (N₀ : ℕ)
    (hmeshes : ∀ n : ℕ, N₀ ≤ n → ∃ q : ℕ → V, MeshEstimates S Φ v L C n q)
    (η : ℝ) (hη : 0 < η) :
    ∃ steps : List (ℝ × V),
      (∀ step ∈ steps, 0 ≤ step.1 ∧ S.Available step.2) ∧
      splitTime steps = L ∧ ‖splitMap Φ steps (v 0) - v L‖ < η := by
  let K : ℝ := C * L ^ 2 * Real.exp (C * L)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N, hN, hsmall⟩ := Timestepping.exists_finite_mesh K hK η hη
  let n := max N₀ N
  have hn₀ : N₀ ≤ n := Nat.le_max_left N₀ N
  have hnN : N ≤ n := Nat.le_max_right N₀ N
  have hn : 0 < n := lt_of_lt_of_le hN hnN
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  obtain ⟨q, hq, hstable, hdefect⟩ := hmeshes n hn₀
  refine ⟨uniformSteps (L / (n : ℝ)) q n,
    uniformSteps_available S _ (div_nonneg hL (Nat.cast_nonneg n)) q n hq, ?_, ?_⟩
  · rw [splitTime_uniformSteps]
    field_simp
  · rw [splitMap_uniformSteps]
    calc
      ‖splitIterate Φ (L / (n : ℝ)) q (v 0) n - v L‖ ≤
          (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) :=
        uniform_splitting_error Φ v L C hL hC q n hn hstable hdefect
      _ = K / (n : ℝ) := by dsimp [K]; ring
      _ < η := hsmall n hnN

/-- Exact-terminal-time replacement deduced from the quantified local defect
and stability estimates of the actual uniform splitting recursion.

For each truncated interval `0 < L < T`, one constant `C` and one mesh
threshold must work for all finer meshes. The statement exposes precisely
the PDE stability, consistency, and uniform-neighborhood hypotheses. The proof derives convergence, finite-word
implementation, positive padding, and exact terminal time without assuming
any one of these conclusions. -/
theorem exact_time_replacement_of_local_estimates
    (S : Reachability V) (Φ : ℝ × V → V)
    (hflow : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ S.smooth, S.reaches a x (Φ (a, x)))
    (hcont : ∀ a : ℝ, 0 ≤ a → Continuous (fun x => Φ (a, x)))
    (v : ℝ → V) (hv₀ : v 0 ∈ S.smooth) (T : ℝ) (hT : 0 < T)
    (hjoint : ContinuousAt Φ (0, v T)) (hidentity : Φ (0, v T) = v T)
    (hv : ContinuousAt v T)
    (hlocal : ∀ L : ℝ, 0 < L → L < T →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
        ∀ n : ℕ, N₀ ≤ n → ∃ q : ℕ → V, MeshEstimates S Φ v L C n q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : V, S.reaches T (v 0) y ∧ ‖y - v T‖ < ε := by
  apply exact_time_replacement_of_splittings S Φ hflow hcont v (v 0) hv₀ T hT
    hjoint hidentity hv ?_ ε hε
  intro L hL hLT η hη
  obtain ⟨C, hC, N₀, hmeshes⟩ := hlocal L hL hLT
  exact exists_splitting_of_local_estimates S Φ v L C hL.le hC N₀ hmeshes η hη

end FlowAnalysis.EndpointReplacement

