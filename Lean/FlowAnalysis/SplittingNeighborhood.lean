module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.EndpointReplacement

@[expose] public section

/-!
# Uniform neighborhood control for finite splitting meshes

The local stability estimate need only hold while the actual splitting error
lies in a fixed neighborhood. A scalar induction proves that sufficiently
fine meshes never leave that neighborhood. The proof controls every prefix
of every finer mesh, rather than assuming that the iterates stay bounded.

The scalar error can be a derivative-energy norm. Only the final endpoint
is compared with the ambient Sobolev norm, using one fixed comparison
constant; no norm-equivalence constant is multiplied once per step.
-/

namespace FlowAnalysis.SplittingNeighborhood

/-- The elementary prefix bound is increasing with the number of steps. -/
theorem prefix_bound_mono {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {k n : ℕ} (hkn : k ≤ n) :
    (k : ℝ) * b * a ^ k ≤ (n : ℝ) * b * a ^ n := by
  have ha₀ : 0 ≤ a := le_trans zero_le_one ha
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hb)
    (pow_le_pow_right₀ ha hkn) (pow_nonneg ha₀ k)
    (mul_nonneg (Nat.cast_nonneg n) hb)

/-- A recurrence valid only inside the radius proves its own validity at
every step when the finite global comparison bound is smaller than that
radius. No recurrence outside the neighborhood is used. -/
theorem local_recurrence_prefix_bound (e : ℕ → ℝ) (a b R : ℝ)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hzero : e 0 ≤ 0) (n : ℕ)
    (hsmall : (n : ℝ) * b * a ^ n < R)
    (hstep : ∀ k < n, e k < R → e (k + 1) ≤ a * e k + b) :
    ∀ k ≤ n, e k ≤ (k : ℝ) * b * a ^ k ∧ e k < R := by
  have ha₀ : 0 ≤ a := le_trans zero_le_one ha
  have hbound : ∀ k ≤ n, e k ≤ (k : ℝ) * b * a ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_mul] using hzero
    | succ k ih =>
      intro hkn
      have hk : k ≤ n := Nat.le_of_succ_le hkn
      have hklt : k < n := Nat.lt_of_succ_le hkn
      have he := ih hk
      have hinside : e k < R :=
        lt_of_le_of_lt (he.trans (prefix_bound_mono ha hb hk)) hsmall
      have hpow : (1 : ℝ) ≤ a ^ (k + 1) := one_le_pow₀ ha
      have hbpow : b ≤ b * a ^ (k + 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hb
      calc
        e (k + 1) ≤ a * e k + b := hstep k hklt hinside
        _ ≤ a * ((k : ℝ) * b * a ^ k) + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left he ha₀) b
        _ ≤ a * ((k : ℝ) * b * a ^ k) + b * a ^ (k + 1) :=
          add_le_add_right hbpow _
        _ = ((k + 1 : ℕ) : ℝ) * b * a ^ (k + 1) := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring
  intro k hk
  exact ⟨hbound k hk,
    lt_of_le_of_lt ((hbound k hk).trans (prefix_bound_mono ha hb hk)) hsmall⟩

/-- The finite scalar comparison bound has exactly the usual inverse-mesh
form, with no asymptotic notation needed in the proof. -/
theorem uniform_weight_identity (C L : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (C * (L / (n : ℝ)) ^ 2) *
      Real.exp (C * (L / (n : ℝ))) ^ n =
        (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hexp : Real.exp (C * (L / (n : ℝ))) ^ n = Real.exp (C * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hexp]
  congr 1
  field_simp

/-- The local stability recurrence controls every intermediate error in
the same norm in which stability was proved. -/
theorem uniform_local_recurrence_bound (e : ℕ → ℝ) (C L R : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hzero : e 0 ≤ 0)
    (n : ℕ) (hn : 0 < n)
    (hsmall : (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) < R)
    (hstep : ∀ k < n, e k < R → e (k + 1) ≤
      Real.exp (C * (L / (n : ℝ))) * e k + C * (L / (n : ℝ)) ^ 2) :
    ∀ k ≤ n,
      e k ≤ (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) ∧ e k < R := by
  have ha : 1 ≤ Real.exp (C * (L / (n : ℝ))) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hb : 0 ≤ C * (L / (n : ℝ)) ^ 2 := by positivity
  have hs : (n : ℝ) * (C * (L / (n : ℝ)) ^ 2) *
      Real.exp (C * (L / (n : ℝ))) ^ n < R := by
    rw [uniform_weight_identity C L n hn]
    exact hsmall
  have he := local_recurrence_prefix_bound e _ _ R ha hb hzero n hs hstep
  intro k hk
  refine ⟨?_, (he k hk).2⟩
  calc
    e k ≤ (k : ℝ) * (C * (L / (n : ℝ)) ^ 2) *
        Real.exp (C * (L / (n : ℝ))) ^ k := (he k hk).1
    _ ≤ (n : ℝ) * (C * (L / (n : ℝ)) ^ 2) *
        Real.exp (C * (L / (n : ℝ))) ^ n := prefix_bound_mono ha hb hk
    _ = (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) :=
      uniform_weight_identity C L n hn

/-- One mesh threshold simultaneously enforces the prescribed short-time
horizon and the error-neighborhood condition for every finer mesh. -/
theorem exists_uniform_mesh_threshold (C L R H : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 < R) (hH : 0 < H) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      L / (n : ℝ) < H ∧
      (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) < R := by
  let K : ℝ := C * L ^ 2 * Real.exp (C * L)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N₁, hN₁, herror⟩ := Timestepping.exists_finite_mesh K hK R hR
  obtain ⟨N₂, _, htime⟩ := Timestepping.exists_finite_mesh L hL H hH
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁ (Nat.le_max_left _ _), ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (Nat.le_max_right _ _).trans hn
  refine ⟨htime n hn₂, ?_⟩
  calc
    (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) = K / (n : ℝ) := by
      dsimp [K]
      ring
    _ < R := herror n hn₁

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smoothness of the actual splitting iterates is a separate induction.
An available increment alone need not be smooth, so smoothness of the
chosen increments is an explicit premise here. -/
theorem splitIterate_mem_smooth (S : Reachability V) (Φ : ℝ × V → V)
    (Δ : ℝ) (q : ℕ → V) (x : V) (hx : x ∈ S.smooth) (n : ℕ)
    (hflow : ∀ y ∈ S.smooth, Φ (Δ, y) ∈ S.smooth)
    (hq : ∀ k < n, q k ∈ S.smooth) :
    ∀ k ≤ n, EndpointReplacement.splitIterate Φ Δ q x k ∈ S.smooth := by
  intro k
  induction k with
  | zero => intro _; exact hx
  | succ k ih =>
    intro hkn
    exact S.smooth.add_mem
      (hflow _ (ih (Nat.le_of_succ_le hkn)))
      (hq k (Nat.lt_of_succ_le hkn))

/-- Ideal splitting convergence with stability measured in an auxiliary
error norm. The fixed norm-comparison constant is applied only once, at
the terminal state; neighborhood membership is derived from the local
recurrence for the actual error scalars. -/
theorem exists_splitting_of_local_recurrence
    (S : Reachability V) (Φ : ℝ × V → V) (v : ℝ → V)
    (L C K R H : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : 0 < R) (hH : 0 < H) (N₀ : ℕ)
    (hmeshes : ∀ n : ℕ, N₀ ≤ n → 0 < n → L / (n : ℝ) ≤ H →
      ∃ q : ℕ → V, ∃ e : ℕ → ℝ,
        (∀ k < n, S.Available (q k)) ∧ e 0 ≤ 0 ∧
        (∀ k < n, e k < R → e (k + 1) ≤
          Real.exp (C * (L / (n : ℝ))) * e k + C * (L / (n : ℝ)) ^ 2) ∧
        ‖EndpointReplacement.splitIterate Φ (L / (n : ℝ)) q (v 0) n - v L‖ ≤ K * e n)
    (η : ℝ) (hη : 0 < η) :
    ∃ steps : List (ℝ × V),
      (∀ step ∈ steps, 0 ≤ step.1 ∧ S.Available step.2) ∧
      EndpointReplacement.splitTime steps = L ∧
      ‖EndpointReplacement.splitMap Φ steps (v 0) - v L‖ < η := by
  have hKone : 0 < K + 1 := by linarith
  have hsmallpos : 0 < min R (η / (K + 1)) :=
    lt_min hR (div_pos hη hKone)
  obtain ⟨N, hN, hthreshold⟩ := exists_uniform_mesh_threshold C L
    (min R (η / (K + 1))) H hC hL hsmallpos hH
  let n := max N₀ N
  have hn₀ : N₀ ≤ n := Nat.le_max_left _ _
  have hnN : N ≤ n := Nat.le_max_right _ _
  have hn : 0 < n := lt_of_lt_of_le hN hnN
  have ht := hthreshold n hnN
  obtain ⟨q, e, hq, hezero, hstep, hendpoint⟩ := hmeshes n hn₀ hn ht.1.le
  have herrorR : (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) < R :=
    lt_of_lt_of_le ht.2 (min_le_left _ _)
  have he := uniform_local_recurrence_bound e C L R hC hL hezero n hn herrorR hstep
  have hweight : 0 ≤ (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) := by positivity
  have herrorη : (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) < η / (K + 1) :=
    lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hfinal : K * ((C * L ^ 2 / (n : ℝ)) * Real.exp (C * L)) < η := by
    have hh := (lt_div_iff₀ hKone).mp herrorη
    nlinarith
  refine ⟨EndpointReplacement.uniformSteps (L / (n : ℝ)) q n,
    EndpointReplacement.uniformSteps_available S _ (div_nonneg hL (Nat.cast_nonneg n))
      q n hq, ?_, ?_⟩
  · rw [EndpointReplacement.splitTime_uniformSteps]
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
  · rw [EndpointReplacement.splitMap_uniformSteps]
    exact lt_of_le_of_lt
      (hendpoint.trans (mul_le_mul_of_nonneg_left (he n le_rfl).1 hK)) hfinal

/-- Exact-terminal-time replacement can use a genuine derivative-energy
error throughout the mesh analysis. The only ambient norm comparison is
the final fixed-factor estimate, after the neighborhood bootstrap. -/
theorem exact_time_replacement_of_local_recurrence
    (S : Reachability V) (Φ : ℝ × V → V)
    (hflow : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ S.smooth, S.reaches a x (Φ (a, x)))
    (hcont : ∀ a : ℝ, 0 ≤ a → Continuous (fun x => Φ (a, x)))
    (v : ℝ → V) (hv₀ : v 0 ∈ S.smooth) (T : ℝ) (hT : 0 < T)
    (hjoint : ContinuousAt Φ (0, v T)) (hidentity : Φ (0, v T) = v T)
    (hv : ContinuousAt v T)
    (hlocal : ∀ L : ℝ, 0 < L → L < T →
      ∃ C K R H : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < R ∧ 0 < H ∧ ∃ N₀ : ℕ,
        ∀ n : ℕ, N₀ ≤ n → 0 < n → L / (n : ℝ) ≤ H →
          ∃ q : ℕ → V, ∃ e : ℕ → ℝ,
            (∀ k < n, S.Available (q k)) ∧ e 0 ≤ 0 ∧
            (∀ k < n, e k < R → e (k + 1) ≤
              Real.exp (C * (L / (n : ℝ))) * e k + C * (L / (n : ℝ)) ^ 2) ∧
            ‖EndpointReplacement.splitIterate Φ (L / (n : ℝ)) q (v 0) n - v L‖ ≤ K * e n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : V, S.reaches T (v 0) y ∧ ‖y - v T‖ < ε := by
  apply EndpointReplacement.exact_time_replacement_of_splittings S Φ hflow hcont
    v (v 0) hv₀ T hT hjoint hidentity hv ?_ ε hε
  intro L hL hLT η hη
  obtain ⟨C, K, R, H, hC, hK, hR, hH, N₀, hmeshes⟩ := hlocal L hL hLT
  exact exists_splitting_of_local_recurrence S Φ v L C K R H hL.le hC hK hR hH
    N₀ hmeshes η hη

end FlowAnalysis.SplittingNeighborhood
