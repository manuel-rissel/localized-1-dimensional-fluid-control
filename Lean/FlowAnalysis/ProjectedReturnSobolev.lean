module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ProjectedReturnVolume
public import FlowAnalysis.UniformSobolevPullback
public import FlowAnalysis.MixedLinearity
public import FlowAnalysis.CharacteristicBounds

@[expose] public section

/-!
# Same-order Sobolev estimates for the actual projected return transport

The transport in this module is the inverse of the actual smooth schedule
built from projected localized sources.  Its lattice equivariance, smoothness
and preservation of the given Haar measure are proved properties of that
construction.  Only the two fixed smooth periodic operator coefficients are
inputs.  No transport, invariant measure or norm inequality is supplied.

For a returning word the initial and final characteristic feet coincide,
so the actual two-endpoint formula is a sum of two weighted pullbacks by
this one inverse.  Its genuine Fourier H^n norm is bounded uniformly in
time, with a constant chosen before either endpoint field.  Instantiating
the coefficients with the particular characteristic formula is a
separate algebraic and regularity step.
-/

noncomputable section

namespace FlowAnalysis.ProjectedReturnSobolev

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev CoreTransportSobolev
open ProjectedReturnTrajectory ProjectedReturnVolume

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

/-- A fixed coefficient family; the only premises concern this coefficient. -/
structure Coefficient where
  value : ℝ × Plane → Plane →L[ℝ] Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) value
  periodic : ∀ t p k, value (t, p + shift 1 k) = value (t, p)

/-- Every geometric field is filled by the actual return construction. -/
def pullbackData (w : Word (ω := ω)) (A : Coefficient) (t : ℝ) :
    SobolevWeightedPullback.Data where
  coefficient := fun p => A.value (t, p)
  transport := (trajectoryHomeomorph w t).symm
  coefficient_smooth := A.smooth.comp (contDiff_const.prodMk contDiff_id)
  transport_smooth := (trajectory_inverse_contDiff w).comp
    (contDiff_const.prodMk contDiff_id)
  coefficient_periodic := A.periodic t
  transport_equivariant := trajectory_inverse_shift w t
  quotient := ⟨(quotientHomeomorph w t).symm, (quotientHomeomorph w t).symm.continuous⟩
  quotient_lift := fun p => (quotientHomeomorph_inverse_toTorus w t p).symm
  preserves_volume := quotientHomeomorph_inverse_measurePreserving w t

/-- Literal physical formula, before passing to its Sobolev realization. -/
def endpointField (w : Word (ω := ω)) (A₀ A₁ : Coefficient)
    (v₀ v₁ : Plane → Plane) (t : ℝ) (p : Plane) : Plane :=
  A₀.value (t, p) (v₀ ((trajectoryHomeomorph w t).symm p)) +
    A₁.value (t, p) (v₁ ((trajectoryHomeomorph w t).symm p))

theorem endpointField_contDiff (w : Word (ω := ω)) (A₀ A₁ : Coefficient)
    (v₀ v₁ : Plane → Plane)
    (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => endpointField w A₀ A₁ v₀ v₁ q.1 q.2) :=
  (A₀.smooth.clm_apply (hv₀.comp (trajectory_inverse_contDiff w))).add
    (A₁.smooth.clm_apply (hv₁.comp (trajectory_inverse_contDiff w)))

theorem endpointField_periodic (w : Word (ω := ω)) (A₀ A₁ : Coefficient)
    (v₀ v₁ : Plane → Plane)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
    (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) (t : ℝ) (p : Plane) (k : Lattice) :
    endpointField w A₀ A₁ v₀ v₁ t (p + shift 1 k) = endpointField w A₀ A₁ v₀ v₁ t p := by
  simp only [endpointField, A₀.periodic, A₁.periodic, trajectory_inverse_shift, hp₀, hp₁]

def endpointSobolev (w : Word (ω := ω)) (A₀ A₁ : Coefficient) (n : ℕ)
    (v₀ v₁ : Plane → Plane)
    (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
    (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (endpointField w A₀ A₁ v₀ v₁ t)
    ((endpointField_contDiff w A₀ A₁ v₀ v₁ hv₀ hv₁).comp
      (contDiff_const.prodMk contDiff_id))
    (endpointField_periodic w A₀ A₁ v₀ v₁ hp₀ hp₁ t)

theorem endpointSobolev_eq_sum (w : Word (ω := ω)) (A₀ A₁ : Coefficient) (n : ℕ)
    (v₀ v₁ : Plane → Plane)
    (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
    (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p) (t : ℝ) :
    endpointSobolev w A₀ A₁ n v₀ v₁ hv₀ hv₁ hp₀ hp₁ t =
      SobolevWeightedPullback.weightedSobolev (pullbackData w A₀ t) n v₀ hv₀ hp₀ +
      SobolevWeightedPullback.weightedSobolev (pullbackData w A₁ t) n v₁ hv₁ hp₁ := by
  exact MixedLinearity.planarSobolev_add n
    (SobolevWeightedPullback.weighted (pullbackData w A₀ t) v₀)
    (SobolevWeightedPullback.weighted (pullbackData w A₁ t) v₁)
    (SobolevWeightedPullback.weighted_contDiff (pullbackData w A₀ t) v₀ hv₀)
    (SobolevWeightedPullback.weighted_contDiff (pullbackData w A₁ t) v₁ hv₁)
    (SobolevWeightedPullback.weighted_periodic (pullbackData w A₀ t) v₀ hp₀)
    (SobolevWeightedPullback.weighted_periodic (pullbackData w A₁ t) v₁ hp₁)

/-- The constant depends on the actual schedule, fixed coefficients, compact
time set and derivative order, but not on time or either endpoint field. -/
theorem exists_uniform_norm_bound (w : Word (ω := ω)) (A₀ A₁ : Coefficient)
    (S : Set ℝ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
      (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
      ‖endpointSobolev w A₀ A₁ n v₀ v₁ hv₀ hv₁ hp₀ hp₁ t‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨C, hC, hb⟩ := UniformSobolevPullback.exists_uniform_two_endpoint_norm_bound
    (pullbackData w A₀) (pullbackData w A₁) A₀.smooth A₁.smooth
    (trajectory_inverse_contDiff w) (trajectory_inverse_contDiff w) S hS n
  refine ⟨C, hC, ?_⟩
  intro t ht v₀ v₁ hv₀ hv₁ hp₀ hp₁
  rw [endpointSobolev_eq_sum]
  exact hb t ht v₀ v₁ hv₀ hv₁ hp₀ hp₁

/-- The actual Leray-projected two-endpoint field on the full return interval
has the same endpoint Sobolev order and one endpoint-independent constant. -/
theorem exists_return_interval_projected_bound (words : List (Word (ω := ω)))
    (A₀ A₁ : Coefficient) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v₀ v₁ : Plane → Plane)
      (hv₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (hv₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p)
      (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
      ‖projection (n : ℝ) (endpointSobolev (VisitingLoops.concatenateLoops words)
        A₀ A₁ n v₀ v₁ hv₀ hv₁ hp₀ hp₁ t)‖ ≤
        C * (‖planarSobolev n v₀ hv₀ hp₀‖ + ‖planarSobolev n v₁ hv₁ hp₁‖) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_norm_bound
    (VisitingLoops.concatenateLoops words) A₀ A₁ (Icc 0 1) isCompact_Icc n
  exact ⟨C, hC, fun t ht v₀ v₁ hv₀ hv₁ hp₀ hp₁ =>
    (projection_norm_le _ _).trans (hb t ht v₀ v₁ hv₀ hv₁ hp₀ hp₁)⟩

/-- The generic characteristic notation uses exactly this actual inverse. -/
theorem initialFoot_eq_inverse (w : Word (ω := ω)) (q : ℝ × Plane) :
    CharacteristicBounds.initialFoot (fun t => (trajectoryHomeomorph w t).toEquiv) q =
      (trajectoryHomeomorph w q.1).symm q.2 := rfl

/-- At the final time of a returning schedule the other characteristic foot
is the same actual inverse; there is no second assumed transport. -/
theorem finalFoot_return_eq_inverse (words : List (Word (ω := ω))) (q : ℝ × Plane) :
    CharacteristicBounds.finalFoot
      (fun t => (trajectoryHomeomorph (VisitingLoops.concatenateLoops words) t).toEquiv) 1 q =
      (trajectoryHomeomorph (VisitingLoops.concatenateLoops words) q.1).symm q.2 :=
  trajectory_return_final words _

end FlowAnalysis.ProjectedReturnSobolev
