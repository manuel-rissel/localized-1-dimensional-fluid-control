module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalSplittingConvergence
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform convergence of the physical splitting over compact families

For each fixed reference, compare a nearby member's splitting iterates
with the fixed exact solution. Perturbations of the initial data and
of the projected forcing are estimated in the derivative-energy norm.
Only the fixed reference supplies the high regularity bounds used in
the local defect and stability estimates. A finite cover supplies one
mesh threshold for the entire parameter space.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FamilySplitting

open FlowAnalysis Set Filter Metric RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalReferenceEstimates DerivativeEnergyNorm
open scoped Topology

variable {ν T : ℝ}

/-- The mesh uses the data of w. The comparison curve, which supplies
the stability constants, is the exact solution v. -/
def error (D : SmoothFreeEvolution.Data ν) (m : ℕ) (v w : Reference ν T)
    (Δ : ℝ) (k : ℕ) : ℝ :=
  energyNorm m (realize m (PhysicalSplitStates.iterate D w.force Δ (w.state 0) k) -
    realize m (v.state ((k : ℝ) * Δ)))

theorem error_step (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (v w : Reference ν T) (est : LocalEstimates D m v)
    {Δ η : ℝ} (hΔ : 0 < Δ) (hsmall : Δ ≤ est.horizon) (k : ℕ)
    (ht : (k : ℝ) * Δ ∈ Icc (0 : ℝ) T)
    (hend : (k : ℝ) * Δ + Δ ≤ T) (hnear : error D m v w Δ k < 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) T, energyNorm m
      (projection (m : ℝ) (realize m (field w.force t)) -
        projection (m : ℝ) (realize m (field v.force t))) ≤ η) :
    error D m v w Δ (k+1) ≤ Real.exp (est.constant * Δ) * error D m v w Δ k +
      est.constant * Δ ^ 2 + Δ * η := by
  let t := (k : ℝ) * Δ
  let z := PhysicalSplitStates.iterate D w.force Δ (w.state 0) k
  let P := fun u : Reference ν T => projection (m : ℝ) (realize m (field u.force t))
  let a := realize m (D.curve z Δ) - realize m (D.curve (v.state t) Δ)
  let b := realize m (D.curve (v.state t) Δ) + Δ • P v - realize m (v.state (t+Δ))
  have hdiv := PhysicalSplitStates.iterate_divergence D w.force Δ (w.state 0)
    (w.divergence 0 ⟨le_rfl,ht.1.trans ht.2⟩) k
  have hz : energyNorm m (realize m (z - v.state t)) ≤ 1 := by
    rw [map_sub]
    exact hnear.le
  have ha : energyNorm m a ≤ Real.exp (est.constant * Δ) * error D m v w Δ k :=
    est.stability hΔ hsmall t ht z hdiv hz
  have hb : energyNorm m b ≤ est.constant * Δ ^ 2 := est.defect hΔ hsmall t ht hend
  have hc : energyNorm m (Δ • (P w - P v)) ≤ Δ * η := by
    rw [energyNorm_smul,abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left (hf t ht) hΔ.le
  have he : error D m v w Δ (k+1) = energyNorm m (a + b + Δ • (P w - P v)) := by
    unfold error
    apply congrArg (energyNorm m)
    rw [PhysicalSplitStates.iterate, map_add, ← PhysicalSplitStates.jump,
      PhysicalSplitStates.jump_eq, Nat.cast_succ, add_mul, one_mul, smul_sub]
    change realize m (D.curve z Δ) + Δ • P w - realize m (v.state (t+Δ)) = _
    unfold a b
    abel
  rw [he]
  exact (energyNorm_add_le m _ _).trans
    (add_le_add ((energyNorm_add_le m _ _).trans (add_le_add ha hb)) hc)

/-- The initial error η and the accumulated forcing error tη amplify
by at most exp(Ct). Subtracting this bound leaves the same recurrence
as for a mesh with exact data. -/
theorem perturbed_bound (e : ℕ → ℝ) {C η R : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hT : 0 < T) (hR : R ≤ 1) {n : ℕ} (hn : 0 < n)
    (hinit : e 0 ≤ η)
    (hpert : (η + T*η) * Real.exp (C*T) < R/2)
    (hmesh : (C*T^2/(n : ℝ)) * Real.exp (C*T) < R/2)
    (hstep : ∀ k < n, e k < 1 → e (k+1) ≤
      Real.exp (C*(T/(n : ℝ))) * e k + C*(T/(n : ℝ))^2 + T/(n : ℝ)*η) :
    ∀ k ≤ n, e k < R := by
  let Δ := T / (n : ℝ)
  let a := Real.exp (C*Δ)
  let w := fun k : ℕ => (η + (k : ℝ)*Δ*η) * a^k
  have hΔ : 0 ≤ Δ := div_nonneg hT.le (Nat.cast_nonneg n)
  have ha : 1 ≤ a := Real.one_le_exp_iff.mpr (mul_nonneg hC hΔ)
  have hweight : ∀ k ≤ n, w k < R/2 := by
    intro k hk
    have ht : (k : ℝ)*Δ ≤ T := (PhysicalSplitStates.mesh_time_mem hT.le hn hk).2
    have hpow : a^k ≤ Real.exp (C*T) := by
      unfold a
      rw [← Real.exp_nat_mul,Real.exp_le_exp, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ht hC
    exact lt_of_le_of_lt (mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hη)) hpow
      (pow_nonneg (zero_le_one.trans ha) _) (by positivity)) hpert
  let d := fun k => e k - w k
  have hzero : d 0 ≤ 0 := by simpa [d,w] using sub_nonpos.mpr hinit
  have hb : ∀ k ≤ n, d k ≤ (C*T^2/(n : ℝ)) * Real.exp (C*T) ∧ d k < R/2 := by
    apply SplittingNeighborhood.uniform_local_recurrence_bound d C T (R/2)
      hC hT.le hzero n hn hmesh
    intro k hk hdk
    have he : e k < 1 := by
      unfold d at hdk
      linarith only [hdk,hweight k hk.le,hR]
    have hshift : w (k+1) = a*w k + Δ*η*a^(k+1) := by
      simp only [w,Nat.cast_succ,pow_succ]
      ring
    have hstep' : e (k+1) ≤ a * e k + C*Δ^2 + Δ*η := hstep k hk he
    have hw : Δ*η ≤ Δ*η*a^(k+1) :=
      le_mul_of_one_le_right (mul_nonneg hΔ hη) (one_le_pow₀ ha)
    change e (k+1) - w (k+1) ≤ a * (e k - w k) + C*Δ^2
    rw [hshift]
    linarith only [hstep',hw]
  intro k hk
  have h := (hb k hk).2
  unfold d at h
  linarith only [h,hweight k hk]

/-- One fixed smooth reference gives uniform control in a neighborhood
measured only in Hᵐ, even for perturbations whose higher derivatives
are large. -/
theorem local_endpoint (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (hm : 4 ≤ m) (hν : 0 ≤ ν) (hT : 0 < T) (v : Reference ν T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ w : Reference ν T,
      energyNorm m (realize m (w.state 0) - realize m (v.state 0)) ≤ η →
      (∀ t ∈ Icc (0 : ℝ) T, energyNorm m
        (projection (m : ℝ) (realize m (field w.force t)) -
          projection (m : ℝ) (realize m (field v.force t))) ≤ η) →
      ‖realize m (PhysicalSplitStates.iterate D w.force (T / (n : ℝ)) (w.state 0) n) -
        realize m (v.state T)‖ < ε := by
  obtain ⟨est⟩ := exists_local_estimates D m hm hν v
  let C := est.constant
  let R := min ε 1
  have hR : 0 < R := lt_min hε zero_lt_one
  have hK : 0 < (1+T)*Real.exp (C*T) := by positivity
  obtain ⟨η,hη,hη'⟩ := exists_between (div_pos (half_pos hR) hK)
  have hpert : (η + T*η) * Real.exp (C*T) < R/2 := by
    convert (lt_div_iff₀ hK).mp hη' using 1
    ring
  obtain ⟨N,hN,hmesh⟩ := SplittingNeighborhood.exists_uniform_mesh_threshold
    C T (R/2) est.horizon est.constant_nonneg hT.le (half_pos hR) est.horizon_pos
  refine ⟨η,hη,N,hN,?_⟩
  intro n hn w hw hf
  have hpos := hN.trans_le hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
  let Δ := T / (n : ℝ)
  have hΔ : 0 < Δ := div_pos hT hnr
  have he : error D m v w Δ n < R := by
    refine perturbed_bound (error D m v w Δ) est.constant_nonneg hη.le hT
      (min_le_right _ _) hpos ?_ hpert (hmesh n hn).2 ?_ n le_rfl
    · simpa only [error,PhysicalSplitStates.iterate_zero,Nat.cast_zero,zero_mul] using hw
    · intro k hk hnear
      apply error_step D m v w est hΔ (hmesh n hn).1.le k
        (PhysicalSplitStates.mesh_time_mem hT.le hpos hk.le) _ hnear hf
      simpa only [Nat.cast_succ,add_mul,one_mul] using
        (PhysicalSplitStates.mesh_time_mem hT.le hpos (Nat.succ_le_of_lt hk)).2
  have hnΔ : (n : ℝ) * Δ = T := by unfold Δ; field_simp
  rw [error,hnΔ,← map_sub] at he
  rw [← map_sub]
  exact (norm_realize_le_energyNorm _ _).trans_lt (he.trans_le (min_le_left _ _))

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K]

/-- Joint continuity of the physical forcing on the compact interval
gives a whole neighborhood on which the projected perturbations are
uniformly small in the derivative-energy norm. -/
theorem near_force (m : ℕ) (v : K → Reference ν T)
    (hf : Continuous (fun z : K × Icc (0 : ℝ) T => realize m (field (v z.1).force z.2)))
    (p : K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) T, energyNorm m
      (projection (m : ℝ) (realize m (field (v q).force t)) -
        projection (m : ℝ) (realize m (field (v p).force t))) ≤ η := by
  let F : K → C(Icc (0 : ℝ) T,Sobolev (m : ℝ)) := fun q =>
    ⟨fun t => projection (m : ℝ) (realize m (field (v q).force t)),
      (projected_contDiff (v q).force m).continuous.comp continuous_subtype_val⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F ((projection (m : ℝ)).continuous.comp hf)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp
    ((energyNorm_continuous m).continuousAt (x := 0)) η hη
  filter_upwards [Metric.tendsto_nhds.mp (hF.tendsto p) δ hδ] with q hq t ht
  have hlt := (ContinuousMap.dist_lt_iff hδ).mp hq ⟨t,ht⟩
  have hz : dist (F q ⟨t,ht⟩ - F p ⟨t,ht⟩) 0 < δ := by
    rwa [dist_zero_right,← dist_eq_norm]
  have h := hsmall hz
  rw [energyNorm_zero,Real.dist_eq,sub_zero,abs_of_nonneg (energyNorm_nonneg _ _)] at h
  exact h.le

/-- A single mesh works simultaneously for all parameters. The high
reference estimates need no continuity in the parameter. -/
theorem uniform_endpoint [CompactSpace K]
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (hT : 0 < T)
    (v : K → Reference ν T)
    (h₀ : Continuous (fun p => realize m ((v p).state 0)))
    (hf : Continuous (fun z : K × Icc (0 : ℝ) T => realize m (field (v z.1).force z.2)))
    (h₁ : Continuous (fun p => realize m ((v p).state T)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ p,
      ‖realize m (PhysicalSplitStates.iterate D (v p).force (T / (n : ℝ)) ((v p).state 0) n) -
        realize m ((v p).state T)‖ < ε := by
  classical
  let err := fun (q : K) (n : ℕ) => ‖realize m
    (PhysicalSplitStates.iterate D (v q).force (T / (n : ℝ)) ((v q).state 0) n) -
    realize m ((v q).state T)‖
  have hlocal : ∀ p : K, ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n : ℕ, N ≤ n → err q n < ε := by
    intro p
    obtain ⟨η,hη,N,_,hN⟩ := local_endpoint D m hm hν hT (v p) (ε/2) (half_pos hε)
    have hinit : ∀ᶠ q in 𝓝 p, energyNorm m
        (realize m ((v q).state 0) - realize m ((v p).state 0)) ≤ η := by
      have hc := (energyNorm_continuous m).comp
        (h₀.sub (continuous_const (y := realize m ((v p).state 0))))
      have h := (hc.tendsto p).eventually
        (Iio_mem_nhds (show energyNorm m (realize m ((v p).state 0) -
          realize m ((v p).state 0)) < η by rwa [sub_self,energyNorm_zero]))
      exact h.mono (fun _ hq => le_of_lt hq)
    refine ⟨N,?_⟩
    filter_upwards [hinit, near_force m v hf p hη,
      Metric.tendsto_nhds.mp (h₁.tendsto p) (ε/2) (half_pos hε)] with q hq hff hfin n hn
    have h := hN n hn (v q) hq hff
    rw [dist_comm] at hfin
    rw [← dist_eq_norm] at h
    unfold err
    rw [← dist_eq_norm]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h hfin).trans_eq (add_halves ε))
  choose N hN using hlocal
  let U : K → Set K := fun p => {q | ∀ n : ℕ, N p ≤ n → err q n < ε}
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun p _ => hN p)
  refine ⟨max 1 (s.sup N),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n hn q
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (mem_univ q))
  obtain ⟨hps,hpq⟩ := mem_iUnion.mp hp
  exact hpq n ((Finset.le_sup hps).trans ((le_max_right _ _).trans hn))

end ControlFoundations.FamilySplitting
