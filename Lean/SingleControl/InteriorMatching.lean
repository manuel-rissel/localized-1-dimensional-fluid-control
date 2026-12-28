module
public import Boundary.Observations
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Matching a finite number of observations

The argument works in a space of admissible variations. For instance,
on a mean-constrained affine space one can translate the target to zero
and take the derivative only in the zero-mean subspace.
-/

@[expose] public noncomputable section
namespace SingleControl
open Set Filter Metric
open scoped Topology

variable {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]

/-- Uniform approximation by continuous attainable families in the terminal norm. -/
def DenseFamilies (A : Set X) : Prop :=
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (V : C(K,X)) (δ : ℝ), 0 < δ →
    ∃ U : C(K,X), (∀ p, U p ∈ A) ∧ ∀ p, ‖U p - V p‖ < δ

variable [NormedSpace ℝ X] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Set X} {G : X → E} {D : X →L[ℝ] E} {v : X} {ε : ℝ}

/-- Linear observations need no rank condition. -/
theorem linear_match (ha : DenseFamilies A) (L : X →L[ℝ] E) (v : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ A, ‖y-v‖ < ε ∧ L y = L v := by
  apply Boundary.approximate_and_match (ContinuousLinearMap.id ℝ X)
    (fun x => subset_closure ⟨x,rfl⟩) L A _ v ε hε
  intro x R r _ δ hδ
  exact ha ↥(closedBall (0 : L.range) r)
    ⟨fun p => x + R p,continuous_const.add (R.continuous.comp continuous_subtype_val)⟩ δ hδ

set_option maxHeartbeats 800000 in
/-- The nonlinear conclusion of Proposition 3.3. Continuity near v and
differentiability at v suffice. An onto derivative admits a bounded
right inverse R. The approximation error and the Taylor remainder
each use at most half the radius of the Brouwer ball. -/
theorem nonlinear_match (ha : DenseFamilies A) (hc : ∀ᶠ x in 𝓝 v, ContinuousAt G x)
    (hd : HasFDerivAt G D v) (hs : Function.Surjective D) (hε : 0 < ε) :
    ∃ y ∈ A, ‖y-v‖ < ε ∧ G y = G v := by
  obtain ⟨R,hright⟩ := ControlFoundations.Projection.exists_regular_lift
    (ContinuousLinearMap.id ℝ X) (fun x => subset_closure ⟨x,rfl⟩) D hs
  have hR : ∀ p, D (R p) = p := hright
  let M := 1 + ‖R‖
  have hM : 0 < M := by unfold M; positivity
  have ht := hd.isLittleO.def (by positivity : 0 < 1/(2*M))
  obtain ⟨d,hd',hball⟩ := Metric.eventually_nhds_iff.mp (hc.and ht)
  let r := min d ε / M
  have hr : 0 < r := div_pos (lt_min hd' hε) hM
  have he : M * r = min d ε := mul_div_cancel₀ _ hM.ne'
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp
    (D.continuous.continuousAt (x := 0)) (r/2) (half_pos hr)
  let K := ↥(closedBall (0 : E) r)
  let V : C(K,X) :=
    ⟨fun p => v + R p,continuous_const.add (R.continuous.comp continuous_subtype_val)⟩
  obtain ⟨U,hU,hclose⟩ := ha K V (min r δ) (lt_min hr hδ)
  have hdist (p : K) : ‖U p - v‖ < M*r := by
    have hp : ‖(p : E)‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using p.property
    have hsum : U p - v = (U p - V p) + R p := by
      change U p - v = (U p - (v + R p)) + R p
      abel
    rw [hsum]
    refine (norm_add_le _ _).trans_lt ?_
    have h₁ := (hclose p).trans_le (min_le_left _ _)
    have h₂ := (R.le_opNorm p).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    simpa only [M,add_mul,one_mul] using add_lt_add_of_lt_of_le h₁ h₂
  have hnear (p : K) : dist (U p) v < d := by
    rw [dist_eq_norm]
    exact (hdist p).trans_le (he.le.trans (min_le_left _ _))
  have hcont : Continuous fun p => G (U p) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hball (hnear p)).1.comp (U.continuous.continuousAt)
  let B : C(K,E) := ⟨fun p => G (U p) - G v,hcont.sub continuous_const⟩
  have hbound (p : K) : ‖(p : E) - B p‖ ≤ r := by
    have h₁ : ‖D (V p - U p)‖ ≤ r/2 := by
      have hsmall' : dist (V p - U p) 0 < δ := by
        rw [dist_zero_right,norm_sub_rev]
        exact (hclose p).trans_le (min_le_right _ _)
      simpa only [map_zero,dist_zero_right] using (hsmall hsmall').le
    have h₂ : ‖G (U p) - G v - D (U p - v)‖ ≤ r/2 := by
      refine (hball (hnear p)).2.trans ?_
      refine (mul_le_mul_of_nonneg_left (hdist p).le (by positivity : 0 ≤ 1/(2*M))).trans ?_
      exact le_of_eq (by field_simp)
    have hid : (p : E) - B p = D (V p - U p) - (G (U p) - G v - D (U p - v)) := by
      change (p : E) - (G (U p) - G v) =
        D (v + R p - U p) - (G (U p) - G v - D (U p - v))
      rw [map_sub,map_add,hR,map_sub]
      abel
    rw [hid]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves r))
  obtain ⟨p,hp⟩ := ControlFoundations.Projection.zero_of_close_to_id hr.le B hbound
  exact ⟨U p,hU p,(hdist p).trans_le (he.le.trans (min_le_right _ _)),sub_eq_zero.mp hp⟩

end SingleControl
