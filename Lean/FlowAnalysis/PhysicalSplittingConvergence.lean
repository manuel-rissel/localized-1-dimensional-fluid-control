module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalReferenceEstimates
public import FlowAnalysis.PhysicalSplitStates
public import FlowAnalysis.SplittingNeighborhood

@[expose] public section

/-!
# Convergence of the actual physical ideal splitting scheme

The iterates below are literal smooth solenoidal physical fields. Their
error is measured in the derivative-energy norm whose local stability has
prefactor one. The local recurrence is proved from the genuine reference
equation and actual free-flow estimates. A scalar induction then proves
that sufficiently fine meshes stay in the radius where it applies.

Only the final error is compared with the Fourier Sobolev norm. The final
theorem assumes neither a splitting defect nor a stability estimate nor
any a priori bound on unknown splitting iterates. Availability enters only
to label the increments; the analytic convergence proof is independent of
the eventual physical actuator space.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSplittingConvergence

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalForcedReference PhysicalReferenceEstimates DerivativeEnergyNorm

/-- The actual error at every prefix, in the exact norm used for stability. -/
def error {ν T : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (v : Reference ν T) (Δ : ℝ) (k : ℕ) : ℝ :=
  energyNorm m (realize m (PhysicalSplitStates.iterate D v.force Δ (v.state 0) k) -
    realize m (v.state ((k : ℝ) * Δ)))

@[simp] theorem error_zero {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (v : Reference ν T) (Δ : ℝ) : error D m v Δ 0 = 0 := by
  simp only [error, PhysicalSplitStates.iterate_zero, Nat.cast_zero, zero_mul,
    sub_self, energyNorm_zero]

/-- The recurrence is established only inside the local radius. Its later
use does not assume that all mesh iterates remain inside that radius. -/
theorem error_step {ν T : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (v : Reference ν T) (est : LocalEstimates D m v)
    {Δ : ℝ} (hΔ : 0 < Δ) (hsmall : Δ ≤ est.horizon) (k : ℕ)
    (ht : (k : ℝ) * Δ ∈ Icc (0 : ℝ) T)
    (hend : (k : ℝ) * Δ + Δ ≤ T) (hnear : error D m v Δ k < 1) :
    error D m v Δ (k + 1) ≤
      Real.exp (est.constant * Δ) * error D m v Δ k + est.constant * Δ ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hdiv := PhysicalSplitStates.iterate_divergence D v.force Δ (v.state 0)
    (v.divergence 0 hzero) k
  have hnear' : energyNorm m
      (realize m (PhysicalSplitStates.iterate D v.force Δ (v.state 0) k -
        v.state ((k : ℝ) * Δ))) ≤ 1 := by
    simpa only [map_sub, error] using hnear.le
  have hs := est.stability hΔ hsmall ((k : ℝ) * Δ) ht _ hdiv hnear'
  have hd := est.defect hΔ hsmall ((k : ℝ) * Δ) ht hend
  have htime : ((k + 1 : ℕ) : ℝ) * Δ = (k : ℝ) * Δ + Δ := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hdecomp :
      realize m (PhysicalSplitStates.iterate D v.force Δ (v.state 0) (k + 1)) -
        realize m (v.state (((k + 1 : ℕ) : ℝ) * Δ)) =
      (realize m (D.curve (PhysicalSplitStates.iterate D v.force Δ (v.state 0) k) Δ) -
        realize m (D.curve (v.state ((k : ℝ) * Δ)) Δ)) +
      (realize m (D.curve (v.state ((k : ℝ) * Δ)) Δ) +
        Δ • projection (m : ℝ) (realize m (field v.force ((k : ℝ) * Δ))) -
        realize m (v.state ((k : ℝ) * Δ + Δ))) := by
    rw [PhysicalSplitStates.iterate, map_add, htime,
      ← PhysicalSplitStates.jump, PhysicalSplitStates.jump_eq]
    abel
  calc
    error D m v Δ (k + 1) = energyNorm m
        ((realize m (D.curve (PhysicalSplitStates.iterate D v.force Δ (v.state 0) k) Δ) -
          realize m (D.curve (v.state ((k : ℝ) * Δ)) Δ)) +
        (realize m (D.curve (v.state ((k : ℝ) * Δ)) Δ) +
          Δ • projection (m : ℝ) (realize m (field v.force ((k : ℝ) * Δ))) -
          realize m (v.state ((k : ℝ) * Δ + Δ)))) := congrArg (energyNorm m) hdecomp
    _ ≤ _ := energyNorm_add_le m _ _
    _ ≤ Real.exp (est.constant * Δ) * error D m v Δ k + est.constant * Δ ^ 2 :=
      add_le_add hs hd

/-- The ambient endpoint error is bounded by the scalar mesh error with
constant one. The norm comparison is used here only, after iteration. -/
theorem endpoint_norm_le_error {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (v : Reference ν T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    {L : ℝ} (hL : 0 ≤ L) (hLT : L ≤ T) {n : ℕ} (hn : 0 < n) :
    ‖EndpointReplacement.splitIterate (fun p => Φ p.1 p.2) (L / (n : ℝ))
        (PhysicalSplitStates.jump v.force m (L / (n : ℝ)))
        (realize m (v.state 0)) n - realize m (v.state L)‖ ≤
      error D m v (L / (n : ℝ)) n := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hL.trans hLT⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have htime : (n : ℝ) * (L / (n : ℝ)) = L := by field_simp
  rw [← PhysicalSplitStates.realize_iterate D v.force m (L / (n : ℝ))
    (div_nonneg hL (Nat.cast_nonneg n)) (v.state 0) (v.divergence 0 hzero) Φ hΦ n]
  unfold error
  rw [htime]
  simpa only [map_sub] using norm_realize_le_energyNorm m
    (PhysicalSplitStates.iterate D v.force (L / (n : ℝ)) (v.state 0) n - v.state L)

/-- A single threshold controls every prefix of every finer actual physical
mesh. In particular, neighborhood membership is a conclusion of the genuine
equations, and the uniform error has the explicit inverse-mesh bound. -/
theorem uniform_mesh_error {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (v : Reference ν T)
    (L : ℝ) (hL : 0 < L) (hLT : L ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n →
      error D m v (L / (n : ℝ)) k ≤
        (C * L ^ 2 / (n : ℝ)) * Real.exp (C * L) ∧
      error D m v (L / (n : ℝ)) k < 1 := by
  obtain ⟨est⟩ := exists_local_estimates D m hm hν v
  obtain ⟨N, hN, hthreshold⟩ := SplittingNeighborhood.exists_uniform_mesh_threshold
    est.constant L 1 est.horizon est.constant_nonneg hL.le (by norm_num) est.horizon_pos
  refine ⟨est.constant, est.constant_nonneg, N, hN, ?_⟩
  intro n hn
  have hnpos : 0 < n := hN.trans_le hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hΔ : 0 < L / (n : ℝ) := div_pos hL hnreal
  have hth := hthreshold n hn
  apply SplittingNeighborhood.uniform_local_recurrence_bound
    (error D m v (L / (n : ℝ))) est.constant L 1 est.constant_nonneg hL.le
    (by simp only [error_zero, le_refl]) n hnpos hth.2
  intro k hk hnear
  have ht := PhysicalSplitStates.mesh_time_mem hL.le hnpos hk.le
  have ht' := PhysicalSplitStates.mesh_time_mem hL.le hnpos (Nat.succ_le_of_lt hk)
  apply error_step D m v est hΔ hth.1.le k ⟨ht.1, ht.2.trans hLT⟩ ?_ hnear
  have hend := ht'.2.trans hLT
  simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hend

/-- Actual smooth forced references admit arbitrarily accurate finite ideal
splittings. The fixed high bounds, local defect, local free stability, and
neighborhood control of every unknown iterate are all derived. -/
theorem exists_splitting {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    (S : Reachability (Sobolev (m : ℝ))) (v : Reference ν T)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hforce : ∀ t ∈ Icc (0 : ℝ) T,
      S.Available (projection (m : ℝ) (realize m (field v.force t))))
    (L : ℝ) (hL : 0 < L) (hLT : L ≤ T) (η : ℝ) (hη : 0 < η) :
    ∃ steps : List (ℝ × Sobolev (m : ℝ)),
      (∀ step ∈ steps, 0 ≤ step.1 ∧ S.Available step.2) ∧
      EndpointReplacement.splitTime steps = L ∧
      ‖EndpointReplacement.splitMap (fun p => Φ p.1 p.2) steps
        (realize m (v.state 0)) - realize m (v.state L)‖ < η := by
  obtain ⟨est⟩ := exists_local_estimates D m hm hν v
  apply SplittingNeighborhood.exists_splitting_of_local_recurrence S
    (fun p => Φ p.1 p.2) (fun t => realize m (v.state t)) L est.constant 1 1
    est.horizon hL.le est.constant_nonneg (by norm_num) (by norm_num)
    est.horizon_pos 0 ?_ η hη
  intro n _ hn hsmall
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : 0 < L / (n : ℝ) := div_pos hL hnpos
  have htime : ∀ k ≤ n, (k : ℝ) * (L / (n : ℝ)) ∈ Icc (0 : ℝ) T := by
    intro k hk
    have ht := PhysicalSplitStates.mesh_time_mem hL.le hn hk
    exact ⟨ht.1, ht.2.trans hLT⟩
  refine ⟨PhysicalSplitStates.jump v.force m (L / (n : ℝ)),
    error D m v (L / (n : ℝ)), ?_, ?_, ?_, ?_⟩
  · exact PhysicalSplitStates.mesh_jump_available m S v.force hL.le hn
      (fun t ht => hforce t ⟨ht.1, ht.2.trans hLT⟩)
  · simp only [error_zero, le_refl]
  · intro k hk hnear
    apply error_step D m v est hΔ hsmall k (htime k hk.le) ?_ hnear
    have ht := (htime (k + 1) (Nat.succ_le_of_lt hk)).2
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht
  · simpa only [one_mul] using endpoint_norm_le_error D m v Φ hΦ hL.le hLT hn

end FlowAnalysis.PhysicalSplittingConvergence
