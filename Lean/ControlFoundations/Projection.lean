module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Brouwer.brouwer
public import ControlFoundations.Families
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Approximation with an exact finite-dimensional observation

A dense space of regular states admits a regular right inverse for every
surjective finite-dimensional observation. Continuous, uniform approximation
of compact families of regular states then gives approximation and an exact
observation at the same endpoint. The fixed-point theorem used below is
proved using the cubical Sperner lemma.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Projection
open Set Metric
open scoped Topology

variable {S X E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The correction takes values in the regular space, even when the
observation is defined only on the ambient space. -/
theorem exists_regular_lift (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (hP : Function.Surjective P) :
    ∃ R : E →L[ℝ] S, ∀ p, P (i (R p)) = p := by
  have hd : DenseRange (P.comp i) := hP.denseRange.comp hi P.continuous
  have hc : IsClosed ((P.comp i).range : Set E) :=
    (P.comp i).range.closed_of_finiteDimensional
  have hr : (P.comp i).range = ⊤ := by
    ext p
    simp only [Submodule.mem_top, iff_true]
    have hp : p ∈ closure ((P.comp i).range : Set E) := hd p
    rwa [hc.closure_eq] at hp
  obtain ⟨R,hR⟩ := (P.comp i).exists_rightInverse_of_surjective hr
  exact ⟨R,fun p => congrArg (fun f : E →L[ℝ] E => f p) hR⟩

omit [FiniteDimensional ℝ E] in
/-- A regular approximation may be chosen with the exact observation of
the original state. No regularity of the observation vectors is assumed. -/
theorem regular_approximation (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (R : E →L[ℝ] S) (hR : ∀ p, P (i (R p)) = p)
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : S, P (i s) = P x ∧ ‖i s - x‖ < ε := by
  let F : X → X := fun y => y + i (R (P (x-y)))
  have hF : Continuous F := continuous_id.add
    (i.continuous.comp (R.continuous.comp (P.continuous.comp (continuous_const.sub continuous_id))))
  have hFx : F x = x := by simp [F]
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x)) ε hε
  obtain ⟨y,⟨s,rfl⟩,hs⟩ := Metric.mem_closure_iff.mp (hi x) δ hδ
  refine ⟨s + R (P (x-i s)), ?_, ?_⟩
  · simp only [map_add, hR, map_sub]
    abel
  · have h := hclose (show dist (i s) x < δ by simpa only [dist_comm] using hs)
    rw [hFx] at h
    simpa only [F, map_add, dist_eq_norm] using h

/-- A map on a closed ball that differs from the identity by at most its
radius has a zero. This formulation includes the zero-dimensional case. -/
theorem zero_of_close_to_id {r : ℝ} (hr : 0 ≤ r)
    (D : C(closedBall (0 : E) r, E))
    (hD : ∀ p : closedBall (0 : E) r, ‖(p : E) - D p‖ ≤ r) : ∃ p, D p = 0 := by
  have hm : ∀ p : closedBall (0 : E) r, (p : E)-D p ∈ closedBall (0 : E) r := by
    intro p
    simpa only [mem_closedBall,dist_zero_right] using hD p
  have hc : Continuous (fun p : closedBall (0 : E) r => (p : E)-D p) :=
    continuous_subtype_val.sub D.continuous
  let f : C(closedBall (0 : E) r, closedBall (0 : E) r) :=
    ⟨fun p => ⟨(p : E)-D p,hm p⟩,hc.subtype_mk hm⟩
  obtain ⟨p,hp⟩ := brouwer_fixed_point (closedBall (0 : E) r)
    (convex_closedBall (0 : E) r) (isCompact_closedBall _ _)
    ⟨(0 : E), by simpa using hr⟩ f
  have he : (p : E) - D p = p := congrArg Subtype.val hp
  exact ⟨p,sub_eq_self.mp he⟩

/-- If every continuous compact family of regular states admits one
continuous family of attainable approximations, an attainable endpoint
can approximate any state and agree with its finite-dimensional observation.

The hypothesis concerns whole families. Pointwise approximate
controllability alone does not supply it. -/
theorem approximate_and_match (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (attainable : Set X)
    (hfamily : ∀ r : ℝ, 0 < r →
      ∀ v : C(closedBall (0 : P.range) r, S),
      ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, X),
        (∀ p, U p ∈ attainable) ∧ (∀ p, ‖U p - i (v p)‖ < η))
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y-x‖ < ε ∧ P y = P x := by
  let Q : X →L[ℝ] P.range := P.rangeRestrict
  have hQ : Function.Surjective Q := by
    intro p
    obtain ⟨u,hu⟩ := p.property
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨R,hR⟩ := exists_regular_lift i hi Q hQ
  obtain ⟨s,hs,happrox⟩ := regular_approximation i hi Q R hR x (ε/3) (by positivity)
  obtain ⟨d,hd,hsmall⟩ := Metric.continuousAt_iff.mp
    ((i.comp R).continuous.continuousAt (x := (0 : P.range))) (ε/3) (by positivity)
  let r := d/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hRp : ∀ p : closedBall (0 : P.range) r, ‖i (R p)‖ < ε/3 := by
    intro p
    have hp : dist (p : P.range) 0 < d := by
      have hp : ‖(p : P.range)‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using p.property
      rw [dist_zero_right]
      exact hp.trans_lt (show r < d by dsimp [r]; linarith)
    simpa using hsmall hp
  obtain ⟨δ,hδ,hQsmall⟩ := Metric.continuousAt_iff.mp
    (Q.continuous.continuousAt (x := (0 : X))) r hr
  let η := min (ε/3) δ
  have hη : 0 < η := lt_min (by positivity) hδ
  let v : C(closedBall (0 : P.range) r, S) :=
    ⟨fun p => s + R p, continuous_const.add (R.continuous.comp continuous_subtype_val)⟩
  obtain ⟨U,hU,hclose⟩ := hfamily r hr v η hη
  let D : C(closedBall (0 : P.range) r, P.range) :=
    ⟨fun p => Q (U p-x), Q.continuous.comp (U.continuous.sub continuous_const)⟩
  have hD : ∀ p : closedBall (0 : P.range) r, ‖(p : P.range) - D p‖ ≤ r := by
    intro p
    have he : (p : P.range) - D p = - Q (U p - i (v p)) := by
      dsimp [D,v]
      simp only [map_sub,map_add,hR,hs]
      abel
    rw [he,norm_neg]
    have hin : dist (U p - i (v p)) 0 < δ := by
      rw [dist_zero_right]
      exact (hclose p).trans_le (min_le_right _ _)
    have hout := hQsmall hin
    simpa using hout.le
  obtain ⟨p,hp⟩ := zero_of_close_to_id hr.le D hD
  refine ⟨U p,hU p,?_,?_⟩
  · have he : U p-x = (U p-i (v p)) + i (R p) + (i s-x) := by
      dsimp [v]
      rw [map_add]
      abel
    rw [he]
    calc
      ‖(U p-i (v p)) + i (R p) + (i s-x)‖
          ≤ ‖U p-i (v p)‖ + ‖i (R p)‖ + ‖i s-x‖ :=
        by
          have h₁ := norm_add_le ((U p-i (v p)) + i (R p)) (i s-x)
          have h₂ := norm_add_le (U p-i (v p)) (i (R p))
          linarith
      _ < ε := by
        have h₁ := (hclose p).trans_le (min_le_left (ε/3) δ)
        have h₂ := hRp p
        linarith
  · have he : P (U p-x) = 0 := congrArg Subtype.val hp
    rwa [map_sub,sub_eq_zero] at he

/-- The whole compact-family approximation hypothesis of the preceding
theorem follows from a dense collection of available scalar directions
and the analytic last-interval data. No additional uniform selection of
controls is made in the fixed-point argument. -/
theorem approximate_and_match_from_directions (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (attainable D : Set X) (hD : Dense D)
    (hdata : ∀ r : ℝ, 0 < r → Nonempty
      (Families.TerminalFamilyData (P := closedBall (0 : P.range) r) D attainable))
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y-x‖ < ε ∧ P y = P x := by
  apply approximate_and_match i hi P attainable _ x ε hε
  intro r hr v η hη
  obtain ⟨data⟩ := hdata r hr
  let Z : C(closedBall (0 : P.range) r,X) := ⟨fun p => i (v p), i.continuous.comp v.continuous⟩
  exact data.approximate hD Z η hη

end ControlFoundations.Projection
