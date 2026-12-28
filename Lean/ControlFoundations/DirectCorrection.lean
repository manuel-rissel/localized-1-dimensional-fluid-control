module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Projection

/-!
# Exact corrections through a prescribed subspace of increments

The parameter map A need only cover the observable endpoint errors after
applying P. Restricting the Brouwer ball to the range of P ∘ A removes
both the redundant parameters and the observables fixed by conservation
laws. The family may consist of trajectories for the two original inputs.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DirectCorrection

open Set Metric

variable {X E V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform continuous approximation of a family of increments through A
suffices to cancel the observable error whenever it belongs to the range
of P ∘ A. This includes the case where the range is zero. -/
theorem approximate_and_match (P : X →L[ℝ] E) (A : V →L[ℝ] X) (x : X)
    (attainable : Set X)
    (hfamily : ∀ r : ℝ, 0 < r → ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : V) r, X), (∀ p, U p ∈ attainable) ∧
        (∀ p, ‖U p - (x + A p)‖ < η))
    (hrange : ∀ y ∈ attainable, P (y - x) ∈ (P.comp A).range)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y - x‖ < ε ∧ P y = P x := by
  let B := (P.comp A).range
  let Q : V →L[ℝ] B := (P.comp A).rangeRestrict
  have hQ : Function.Surjective Q := by
    intro p
    obtain ⟨w,hw⟩ := p.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨R,hR⟩ := Projection.exists_regular_lift (ContinuousLinearMap.id ℝ V)
    (fun v => subset_closure ⟨v,rfl⟩) Q hQ
  have hPR : ∀ p : B, P (A (R p)) = (p : E) :=
    fun p => congrArg Subtype.val (hR p)
  obtain ⟨d,hd,hsmall⟩ := Metric.continuousAt_iff.mp
    (A.continuous.continuousAt (x := (0 : V))) (ε/2) (by positivity)
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hA : ∀ v : closedBall (0 : V) r, ‖A v‖ < ε/2 := by
    intro v
    have hv : dist (v : V) 0 < d :=
      (mem_closedBall.mp v.property).trans_lt (half_lt_self hd)
    simpa only [map_zero, dist_zero_right] using hsmall hv
  obtain ⟨b,hb,hsmallR⟩ := Metric.continuousAt_iff.mp
    (R.continuous.continuousAt (x := (0 : B))) r hr
  let ρ := b/2
  have hρ : 0 < ρ := half_pos hb
  have hmem : ∀ p : closedBall (0 : B) ρ, R p ∈ closedBall (0 : V) r := by
    intro p
    have hp : dist (p : B) 0 < b :=
      (mem_closedBall.mp p.property).trans_lt (half_lt_self hb)
    simpa only [mem_closedBall,map_zero] using (hsmallR hp).le
  let v : C(closedBall (0 : B) ρ, closedBall (0 : V) r) :=
    ⟨fun p => ⟨R p,hmem p⟩, (R.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  obtain ⟨δ,hδ,hsmallP⟩ := Metric.continuousAt_iff.mp
    (P.continuous.continuousAt (x := (0 : X))) ρ hρ
  obtain ⟨U,hU,hclose⟩ := hfamily r hr (min (ε/2) δ) (lt_min (half_pos hε) hδ)
  let D : C(closedBall (0 : B) ρ, B) :=
    ⟨fun p => ⟨P (U (v p) - x),hrange _ (hU _)⟩,
      (P.continuous.comp ((U.continuous.comp v.continuous).sub continuous_const)).subtype_mk _⟩
  have hD : ∀ p : closedBall (0 : B) ρ, ‖(p : B) - D p‖ ≤ ρ := by
    intro p
    have he : (p.val : E) - P (U (v p) - x) = -P (U (v p) - (x + A (v p))) := by
      rw [← hPR p.val, map_sub, map_sub, map_add]
      change P (A (R p)) - (P (U (v p)) - P x) =
        -(P (U (v p)) - (P x + P (A (R p))))
      abel
    have hin : dist (U (v p) - (x + A (v p))) 0 < δ := by
      rw [dist_zero_right]
      exact (hclose _).trans_le (min_le_right _ _)
    change ‖(p.val : E) - P (U (v p) - x)‖ ≤ ρ
    rw [he, norm_neg]
    simpa only [map_zero,dist_zero_right] using (hsmallP hin).le
  obtain ⟨p,hp⟩ := Projection.zero_of_close_to_id hρ.le D hD
  refine ⟨U (v p),hU _,?_,?_⟩
  · have he : U (v p) - x = U (v p) - (x + A (v p)) + A (v p) := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add ((hclose _).trans_le (min_le_left _ _)) (hA _)).trans_eq
        (add_halves ε))
  · have he : P (U (v p) - x) = 0 := congrArg Subtype.val hp
    rwa [map_sub,sub_eq_zero] at he

end ControlFoundations.DirectCorrection
