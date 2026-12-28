module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolevLimit
public import FlowAnalysis.ClosedIntervalDerivativeLimit
public import FlowAnalysis.PhysicalDriftLipschitz

@[expose] public section

/-! Passing the actual projected Navier--Stokes equation to a smooth limit. -/

noncomputable section

namespace FlowAnalysis.SmoothEvolutionLimit

open Set Filter TorusSobolev RealSmoothSobolev PhysicalDriftLipschitz
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- Uniform convergence in the two higher spatial orders gives convergence
of the genuine nonlinear drift, including its viscous term. -/
theorem rhs_tendstoUniformlyOn {α : Type*} {A : Set α} {ν M : ℝ}
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (m : ℕ)
    (u f : ℕ → α → SmoothField) (v g : α → SmoothField)
    (hu : TendstoUniformlyOn (fun n x => realize (m + 2) (u n x))
      (fun x => realize (m + 2) (v x)) atTop A)
    (hf : TendstoUniformlyOn (fun n x => realize m (f n x))
      (fun x => realize m (g x)) atTop A)
    (hub : ∀ n x, x ∈ A → ‖realize (m + 2) (u n x)‖ ≤ M) :
    TendstoUniformlyOn (fun n x => PhysicalControlReachability.rhs m ν (u n x) (f n x))
      (fun x => PhysicalControlReachability.rhs m ν (v x) (g x)) atTop A := by
  have hvb (x : α) (hx : x ∈ A) : ‖realize (m + 2) (v x)‖ ≤ M :=
    le_of_tendsto (hu.tendsto_at hx).norm (Eventually.of_forall (fun n => hub n x hx))
  let C := lipschitzConstant m ν M
  have hC : 0 ≤ C := lipschitzConstant_nonneg m hν hM
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hη,
    Metric.tendstoUniformlyOn_iff.mp hf _ (show 0 < ε / 2 by positivity)] with n hn hn'
  intro x hx
  have he : ‖realize (m + 2) (u n x - v x)‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev, map_sub] using hn x hx
  have hfe : ‖realize m (f n x) - realize m (g x)‖ < ε / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hn' x hx
  have hP : ‖projection (m : ℝ) (realize m (f n x)) -
      projection (m : ℝ) (realize m (g x))‖ ≤
      ‖realize m (f n x) - realize m (g x)‖ := by
    rw [← map_sub]
    exact projection_norm_le _ _
  have heq : PhysicalControlReachability.rhs m ν (u n x) (f n x) -
      PhysicalControlReachability.rhs m ν (v x) (g x) =
      (SmoothFreeEvolution.rhs m ν (u n x) - SmoothFreeEvolution.rhs m ν (v x)) +
      (projection (m : ℝ) (realize m (f n x)) - projection (m : ℝ) (realize m (g x))) := by
    rw [forced_rhs_eq, forced_rhs_eq]
    abel
  rw [dist_comm, dist_eq_norm, heq]
  calc
    _ ≤ ‖SmoothFreeEvolution.rhs m ν (u n x) - SmoothFreeEvolution.rhs m ν (v x)‖ +
        ‖projection (m : ℝ) (realize m (f n x)) - projection (m : ℝ) (realize m (g x))‖ :=
      norm_add_le _ _
    _ ≤ C * ‖realize (m + 2) (u n x - v x)‖ +
        ‖realize m (f n x) - realize m (g x)‖ :=
      add_le_add (rhs_sub_norm_le m hν _ _ (hub n x hx) (hvb x hx)) hP
    _ < ε := by
      have hmul : (C + 1) * ‖realize (m + 2) (u n x - v x)‖ < ε / 2 := by
        have ht := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp he
        linarith
      nlinarith [norm_nonneg (realize (m + 2) (u n x - v x))]

/-- This limit theorem constructs both the spatially smooth curve and its
actual strong Sobolev time derivative from convergent approximate solutions. -/
theorem exists_solution_limit {ν a b : ℝ} (hν : 0 ≤ ν) (hab : a ≤ b)
    (u f : ℕ → ℝ → SmoothField) (g : ℝ → SmoothField)
    (hlow : UniformCauchySeqOn (fun n t => (realize 0 (u n t)).val) atTop (Icc a b))
    (hbound : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n t, t ∈ Icc a b → ‖realize m (u n t)‖ ≤ M)
    (hf : ∀ m : ℕ, TendstoUniformlyOn (fun n t => realize m (f n t))
      (fun t => realize m (g t)) atTop (Icc a b))
    (heq : ∀ n m t, t ∈ Icc a b → HasDerivWithinAt (fun s => realize m (u n s))
      (PhysicalControlReachability.rhs m ν (u n t) (f n t)) (Icc a b) t)
    (hc : ∀ n m, ContinuousOn
      (fun t => PhysicalControlReachability.rhs m ν (u n t) (f n t)) (Icc a b)) :
    ∃ v : ℝ → SmoothField,
      (∀ m : ℕ, TendstoUniformlyOn (fun n t => realize m (u n t))
        (fun t => realize m (v t)) atTop (Icc a b)) ∧
      ∀ m t, t ∈ Icc a b → HasDerivWithinAt (fun s => realize m (v s))
        (PhysicalControlReachability.rhs m ν (v t) (g t)) (Icc a b) t := by
  obtain ⟨v, hv⟩ := SmoothSobolevLimit.exists_smooth_limit u hlow hbound
  refine ⟨v, hv, fun m t ht => ?_⟩
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  obtain ⟨M, hM, hMb⟩ := hbound (m + 2)
  have hr := rhs_tendstoUniformlyOn hν hM m u f v g (hv (m + 2)) (hf m) hMb
  have hrc := hr.continuousOn (Eventually.of_forall (fun n => hc n m)).frequently
  exact ClosedIntervalDerivativeLimit.hasDerivWithinAt_limit hab hrc
    (Eventually.of_forall (fun n s hs => heq n m s hs))
    (fun s hs => (hv m).tendsto_at hs) hr ht

end FlowAnalysis.SmoothEvolutionLimit
