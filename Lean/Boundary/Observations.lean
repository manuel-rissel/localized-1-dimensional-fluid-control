module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DirectCorrection

/-!
# Exact observations for affine families of regular targets

The observation ball lies in the actual range of the observation, so the
argument also covers conserved or redundant observables. The only families
to be approximated are translates of finite-dimensional linear images of
balls. No continuous choice of controls is needed if their endpoints vary
continuously. We use the existing right-inverse and Brouwer proofs.
-/

@[expose] public section
noncomputable section
namespace Boundary

open Set Metric

variable {S X E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear observations of a dense family. In the boundary application, `i` reconstructs
the velocity of a smooth compactly supported vorticity. -/
theorem approximate_and_match (i : S →L[ℝ] X) (hi : DenseRange i)
    (P : X →L[ℝ] E) (attainable : Set X)
    (hfamily : ∀ (s : S) (R : P.range →L[ℝ] S) (r : ℝ), 0 < r →
      ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, X),
        (∀ p, U p ∈ attainable) ∧ (∀ p, ‖U p - i (s + R p)‖ < η))
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y - x‖ < ε ∧ P y = P x := by
  let Q : X →L[ℝ] P.range := P.rangeRestrict
  have hQ : Function.Surjective Q := by
    intro p
    obtain ⟨u, hu⟩ := p.property
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨R, hR⟩ := ControlFoundations.Projection.exists_regular_lift i hi Q hQ
  obtain ⟨s, hs, hsmall⟩ :=
    ControlFoundations.Projection.regular_approximation i hi Q R hR x (ε / 2) (half_pos hε)
  have hA : ∀ r : ℝ, 0 < r → ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, X), (∀ p, U p ∈ attainable) ∧
        (∀ p, ‖U p - (i s + (i.comp R) p)‖ < η) := by
    intro r hr η hη
    obtain ⟨U, hu, hv⟩ := hfamily s R r hr η hη
    refine ⟨U, hu, fun p => ?_⟩
    simpa only [map_add, ContinuousLinearMap.comp_apply] using hv p
  have hRange : ∀ y ∈ attainable, P (y - i s) ∈ (P.comp (i.comp R)).range := by
    intro y _
    exact ⟨Q (y - i s), congrArg Subtype.val (hR (Q (y - i s)))⟩
  obtain ⟨y, hy, hclose, hobs⟩ := ControlFoundations.DirectCorrection.approximate_and_match
    P (i.comp R) (i s) attainable hA hRange (ε / 2) (half_pos hε)
  refine ⟨y, hy, ?_, hobs.trans (congrArg Subtype.val hs)⟩
  have ht := dist_triangle y (i s) x
  simp only [dist_eq_norm] at ht
  exact ht.trans_lt
    ((add_lt_add hclose hsmall).trans_eq (add_halves ε))

/-- Exact observations on the translate `b + M`. Observations need only
be defined on the variation space. No extension to the ambient space or
surjectivity onto `E` is required. -/
theorem affine_observations (M : Submodule ℝ X) (D : Submodule ℝ M)
    (hd : Dense (D : Set M)) (b : X) (P : M →L[ℝ] E) (attainable : Set X)
    (hfamily : ∀ (s : D) (R : P.range →L[ℝ] D) (r : ℝ), 0 < r →
      ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, M),
        (∀ p, b + (U p : X) ∈ attainable) ∧
        (∀ p, ‖U p - ((s + R p : D) : M)‖ < η))
    (x : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : M, b + (y : X) ∈ attainable ∧
      ‖b + (y : X) - (b + (x : X))‖ < ε ∧ P (y - x) = 0 := by
  have hi : DenseRange D.subtypeL := by
    intro z
    exact closure_mono (show (D : Set M) ⊆ Set.range D.subtypeL from
      fun d h => ⟨⟨d, h⟩, rfl⟩) (hd z)
  obtain ⟨y, hy, hclose, hobs⟩ := approximate_and_match D.subtypeL hi P
    {v : M | b + (v : X) ∈ attainable} hfamily x ε hε
  refine ⟨y, hy, ?_, by rw [map_sub, hobs, sub_self]⟩
  rw [add_sub_add_left_eq_sub]
  exact hclose


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Paired boundary control from uniform approximation and
the solution-map properties. Here `X` is the strong space and `H` the energy
space. The time argument of `free` and `pre` is the duration of the last
free evolution, so `pre τ` describes states at time `T - τ`. The map `free τ`
may be nonlinear and depend on the prescribed force on that specific interval.
The admissible energy error is chosen only after fixing the free duration. -/
theorem terminal_smoothing (i : S →L[ℝ] X) (hi : DenseRange i)
    (j : X →L[ℝ] H) (P : X →L[ℝ] E) (Δ : ℝ)
    (free : ℝ → H → X) (pre : ℝ → Set H) (attainable : Set X)
    (hfree : ∀ τ ∈ Ioo 0 Δ, Continuous (free τ))
    (hshort : ∀ K : Set X, IsCompact K → ∀ η : ℝ, 0 < η →
      ∃ τ ∈ Ioo 0 Δ, ∀ y ∈ K, ‖free τ (j y) - y‖ < η)
    (hjoin : ∀ τ ∈ Ioo 0 Δ, MapsTo (free τ) (pre τ) attainable)
    (hwrite : ∀ τ ∈ Ioo 0 Δ, ∀ (s : S) (R : P.range →L[ℝ] S) (r : ℝ), 0 < r →
      ∀ η : ℝ, 0 < η →
      ∃ U : C(closedBall (0 : P.range) r, H),
        (∀ p, U p ∈ pre τ) ∧ (∀ p, ‖U p - j (i (s + R p))‖ < η))
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y - x‖ < ε ∧ P y = P x := by
  apply approximate_and_match i hi P attainable _ x ε hε
  intro s R r hr η hη
  let V : C(closedBall (0 : P.range) r, X) :=
    ⟨fun p => i (s + R p), i.continuous.comp
      (continuous_const.add (R.continuous.comp continuous_subtype_val))⟩
  obtain ⟨τ, hτ, hnear⟩ := hshort (Set.range V) (isCompact_range V.continuous)
    (η / 2) (half_pos hη)
  let F : C(H, X) := ⟨free τ, hfree τ hτ⟩
  let W : C(closedBall (0 : P.range) r, H) := ⟨fun p => j (V p), j.continuous.comp V.continuous⟩
  have hc : Continuous (fun U : C(closedBall (0 : P.range) r, H) => F.comp U) :=
    ContinuousMap.continuous_postcomp F
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := W)) (η / 2) (half_pos hη)
  obtain ⟨U, hu, herr⟩ := hwrite τ hτ s R r hr δ hδ
  have hUW : dist U W < δ := by
    refine (ContinuousMap.dist_lt_iff hδ).mpr (fun p => ?_)
    rw [dist_eq_norm]
    exact herr p
  refine ⟨F.comp U, fun p => hjoin τ hτ (hu p), ?_⟩
  intro p
  have h₁ : dist (F (U p)) (F (W p)) < η / 2 :=
    (ContinuousMap.dist_lt_iff (half_pos hη)).mp (hclose hUW) p
  have h₂ : dist (F (W p)) (V p) < η / 2 := by
    rw [dist_eq_norm]
    exact hnear (V p) ⟨p, rfl⟩
  rw [← dist_eq_norm]
  exact (dist_triangle (F (U p)) (F (W p)) (V p)).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves η))

end Boundary
