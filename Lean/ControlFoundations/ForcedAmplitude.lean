module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedEvolution

/-!
# Continuity under finite-dimensional changes in the forcing

A common Cauchy sequence of forces is perturbed by a linear combination
of two fixed smooth space-time fields. The perturbation cancels in each
Cauchy estimate. At a fixed approximation index the difference between
two forces depends only on the difference between their amplitudes.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedEvolution

open FlowAnalysis Set Filter MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalPhaseSpace
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 700000

variable {m : ℕ} {ν T : ℝ} {F : ℕ → Family} {K : Type*} [TopologicalSpace K]

def controlled (G : Family) (c : Fin 2 → ℝ) (H : Fin 2 → Family) : Family where
  value t x := G.value t x + (c 0 • (H 0).value t x + c 1 • (H 1).value t x)
  smooth := G.smooth.add (((contDiff_const (c := c 0)).smul (H 0).smooth).add
    ((contDiff_const (c := c 1)).smul (H 1).smooth))
  periodic t x n := by rw [G.periodic,(H 0).periodic,(H 1).periodic]

theorem controlled_field (G : Family) (c : Fin 2 → ℝ) (H : Fin 2 → Family) (t : ℝ) :
    field (controlled G c H) t = field G t + ∑ i, c i • field (H i) t := by
  rw [Fin.sum_univ_two]
  rfl

theorem ForceCauchy.controlled (hF : ForceCauchy m T F) (c : Fin 2 → ℝ) (H : Fin 2 → Family) :
    ForceCauchy m T (fun n => ForcedEvolution.controlled (F n) c H) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hF ε hε
  refine ⟨N,fun n hn k hk => ?_⟩
  simpa only [controlled_field,map_add,add_sub_add_right_eq_sub] using hN n hn k hk

private def perturb (m : ℕ) (H : Fin 2 → Family) (c : Fin 2 → ℝ) (t : ℝ) :=
  ∑ i, c i • realize (m-1) (field (H i) t)

private theorem perturb_continuous (m : ℕ) (H : Fin 2 → Family) :
    Continuous (Function.uncurry (perturb m H)) := by
  unfold Function.uncurry perturb
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul
      ((field_contDiff (H i) (m-1)).continuous.comp continuous_snd)

private def ampCost (m : ℕ) (T : ℝ) (H : Fin 2 → Family) (c : Fin 2 → ℝ) :=
  ∫ t in Icc (0:ℝ) T, ‖perturb m H c t‖^2

private theorem cost_continuous (m : ℕ) (T : ℝ) (H : Fin 2 → Family) :
    Continuous (ampCost m T H) :=
  continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun c t => ‖perturb m H c t‖^2) (by
      change Continuous (fun z : (Fin 2 → ℝ) × ℝ => ‖perturb m H z.1 z.2‖^2)
      exact (perturb_continuous m H).norm.pow 2) isCompact_Icc

private theorem cost_zero (m : ℕ) (T : ℝ) (H : Fin 2 → Family) :
    ampCost m T H 0 = 0 := by simp [ampCost,perturb]

private theorem norm_controlled (m : ℕ) (G : Family) (c : Fin 2 → ℝ) (H : Fin 2 → Family)
    (t : ℝ) :
    realize (m-1) (field (controlled G c H) t) =
      realize (m-1) (field G t) + perturb m H c t := by
  simp only [controlled_field,map_add,map_sum,map_smul,perturb]

private theorem cost_bound_aux {X : Type*} [NormedAddCommGroup X] {u v : ℝ → X}
    (T : ℝ) (hu : Continuous u) (hv : Continuous v) :
    (∫ s in Icc 0 T, ‖u s + v s‖^2) ≤
      2 * ((∫ s in Icc 0 T, ‖u s‖^2) + ∫ s in Icc 0 T, ‖v s‖^2) := by
  have hi : IntegrableOn (fun s => ‖u s‖^2) (Icc 0 T) := (hu.norm.pow 2).integrableOn_Icc
  have hj : IntegrableOn (fun s => ‖v s‖^2) (Icc 0 T) := (hv.norm.pow 2).integrableOn_Icc
  have hk : IntegrableOn (fun s => ‖u s + v s‖^2) (Icc 0 T) :=
    ((hu.add hv).norm.pow 2).integrableOn_Icc
  rw [← integral_add hi hj,← integral_const_mul]
  apply integral_mono hk ((hi.add hj).const_mul _)
  intro s
  change ‖u s + v s‖ ^ 2 ≤ 2 * (‖u s‖ ^ 2 + ‖v s‖ ^ 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u s) (v s)) 2
  nlinarith only [h,sq_nonneg (‖u s‖ - ‖v s‖)]

set_option maxHeartbeats 200000 in
private theorem cost_bound (m : ℕ) (T : ℝ) (G : Family)
    (c : Fin 2 → ℝ) (H : Fin 2 → Family) :
    (∫ s in Icc (0:ℝ) T, ‖realize (m-1) (field (controlled G c H) s)‖^2) ≤
      2 * ((∫ s in Icc (0:ℝ) T, ‖realize (m-1) (field G s)‖^2) + ampCost m T H c) := by
  let u := fun s => realize (m-1) (field G s)
  let v := perturb m H c
  have hu : Continuous u := (field_contDiff G (m-1)).continuous
  have hv : Continuous v := by
    unfold v perturb
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.smul (field_contDiff (H i) (m-1)).continuous
  have he : (fun t => realize (m-1) (field (controlled G c H) t)) = fun t => u t + v t :=
    funext (norm_controlled m G c H)
  change (∫ s in Icc (0:ℝ) T, ‖(fun t => realize (m-1) (field (controlled G c H) t)) s‖^2) ≤ _
  rw [he]
  exact cost_bound_aux T hu hv

private theorem forceDiff_eq (m : ℕ) (u v : Reference ν T) (G : Family)
    (c d : Fin 2 → ℝ) (H : Fin 2 → Family)
    (hu : u.force = controlled G c H) (hv : v.force = controlled G d H) :
    (∫ s in Icc 0 T, ForcedHighCauchy.forceDiff m u v s) = ampCost m T H (c-d) := by
  simp only [ForcedHighCauchy.forceDiff,hu,hv,norm_controlled,add_sub_add_left_eq_sub,
    ampCost,perturb,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem amplitude_stability (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hF : ForceCauchy m T F) (H : Fin 2 → Family) (M B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ u v : Reference ν T, ∀ c d : Fin 2 → ℝ,
      u.force = controlled (F n) c H → v.force = controlled (F n) d H →
      ‖realize m (u.state 0)‖ ≤ M → ‖realize m (v.state 0)‖ ≤ M →
      ampCost m T H c ≤ B → ampCost m T H d ≤ B →
      dist (realize m (u.state 0)) (realize m (v.state 0)) < ρ →
      ampCost m T H (c-d) < ρ →
      dist (realize m (u.state T)) (realize m (v.state T)) < ε := by
  obtain ⟨A,N,hN⟩ := hF.bounded_tail
  obtain ⟨D,_,hD⟩ := ForcedHighBounds.high_bounds m (by omega) (T := T) hν (M^2) (2*(A+B))
  obtain ⟨ρ,hρ,h⟩ := stable_bounded hm hν hT D hε
  refine ⟨ρ,hρ,N,?_⟩
  intro n hn u v c d hu hv hx hy hc hd hxy hcd
  have hb (w : Reference ν T) (b : Fin 2 → ℝ) (hw : w.force = controlled (F n) b H)
      (hx' : ‖realize m (w.state 0)‖ ≤ M) (hb' : ampCost m T H b ≤ B) :
      BoundedPath m D w := by
    apply hD w 0 ⟨le_rfl,hT.le⟩ (pow_le_pow_left₀ (norm_nonneg _) hx' 2)
    rw [hw]
    exact (cost_bound m T (F n) b H).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hN n hn) hb') zero_le_two)
  rw [dist_eq_norm] at hxy ⊢
  exact h u v (hb u c hu hx hc) (hb v d hv hy hd) hxy
    (by rwa [forceDiff_eq m u v (F n) c d H hu hv]) T ⟨hT.le,le_rfl⟩

private theorem amplitude_continuous (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (hF : ForceCauchy m T F) (U : C(K,phase m)) (a : C(K,Fin 2 → ℝ)) (H : Fin 2 → Family)
    (v : K → ℕ → Reference ν T) (Y : K → phase m)
    (hv : ∀ p n, (v p n).force = controlled (F n) (a p) H)
    (hx : ∀ p, Tendsto (fun n => realize m ((v p n).state 0)) atTop (𝓝 (U p).val))
    (hy : ∀ p, Tendsto (fun n => realize m ((v p n).state T)) atTop (𝓝 (Y p).val)) :
    Continuous Y := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ‖(U p).val‖ + 1
  let B := ampCost m T H (a p) + 1
  have hM : ‖(U p).val‖ < M := lt_add_one _
  have hB : ampCost m T H (a p) < B := lt_add_one _
  obtain ⟨ρ,hρ,N,h⟩ := amplitude_stability hm hν hT hF H M B (half_pos hε)
  have hU : Continuous (fun q => (U q).val) := continuous_subtype_val.comp U.continuous
  have h₀ := (hU.norm.tendsto p).eventually (gt_mem_nhds hM)
  have h₁ := (((cost_continuous m T H).comp a.continuous).tendsto p).eventually
    (gt_mem_nhds hB)
  have h₂ := Metric.tendsto_nhds.mp (hU.tendsto p) ρ hρ
  have h₃ : ∀ᶠ q in 𝓝 p, ampCost m T H (a q - a p) < ρ := by
    have hc : Continuous (fun q => ampCost m T H (a q - a p)) :=
      (cost_continuous m T H).comp (a.continuous.sub continuous_const)
    exact (hc.tendsto p).eventually (gt_mem_nhds (by rwa [sub_self,cost_zero]))
  filter_upwards [h₀,h₁,h₂,h₃] with q hq hq' hdist hcost
  rw [Subtype.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ((hy q).dist (hy p)) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N,(hx q).norm.eventually (gt_mem_nhds hq),
    (hx p).norm.eventually (gt_mem_nhds hM),((hx q).dist (hx p)).eventually
    (gt_mem_nhds hdist)] with n hn hnq hnp hn'
  exact (h n hn (v q n) (v p n) (a q) (a p) (hv q n) (hv p n) hnq.le hnp.le
    hq'.le hB.le hn' hcost).le

/-- Continuous terminal states for a fixed rough background and two independently
varying amplitudes. The witnessing smooth solutions use the same background
sequence at every parameter. -/
theorem amplitude_endpoint (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T)
    (F : ℕ → Family) (hF : ForceCauchy m T F)
    (U : C(K,phase m)) (a : C(K,Fin 2 → ℝ)) (H : Fin 2 → Family) :
    ∃ Y : C(K,phase m), ∀ p, ∃ u : ℕ → Reference ν T,
      (∀ n t, field (u n).force t = field (F n) t + ∑ i, a p i • field (H i) t) ∧
      Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 (U p).val) ∧
      Tendsto (fun n => realize m ((u n).state T)) atTop (𝓝 (Y p).val) := by
  choose v hv hx using fun p => approximations m hν T (fun n =>
    controlled (F n) (a p) H) (U p)
  choose E hE using fun p => path_limit hm hν hT (hF.controlled (a p) H)
    (v p) (hv p) (x := U p) (hx p)
  let b : Icc (0:ℝ) T := ⟨T,hT.le,le_rfl⟩
  let Y : K → phase m := fun p => E p b
  have hy (p : K) : Tendsto (fun n => realize m ((v p n).state T)) atTop (𝓝 (Y p).val) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hE p) ε hε] with n hn
    exact (ContinuousMap.dist_apply_le_dist b).trans_lt hn
  refine ⟨⟨Y,amplitude_continuous hm hν hT hF U a H v Y hv hx hy⟩,
    fun p => ⟨v p,?_,hx p,hy p⟩⟩
  intro n t
  rw [hv,controlled_field]

end ControlFoundations.ForcedEvolution
