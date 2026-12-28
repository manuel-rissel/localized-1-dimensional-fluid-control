module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalControlReachability
public import FlowAnalysis.LinearizedProjectionEvolution

@[expose] public section

/-!
# Actual smooth forced reference curves and their fixed compact-time bounds

The input is an actual physical state curve, an actual jointly smooth periodic
physical force, solenoidality, and the genuine Navier--Stokes derivative
equation. No high bound, splitting estimate, stability assertion, or control
conclusion is a field of the reference structure. Compact-time state bounds
and a Lipschitz bound for the projected force are derived below.

For positive viscosity, `ConstructedSmoothEvolution.smoothForce` provides
solutions for prescribed smooth initial data and physical forcing.
-/

noncomputable section

namespace FlowAnalysis.PhysicalForcedReference

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open CanonicalLinearizedProjection LinearizedProjectionEvolution

abbrev Plane := ℝ × ℝ

/-- The actual smooth spatial slice of a jointly smooth physical family. -/
def field (F : Family) (t : ℝ) : SmoothField :=
  ⟨F.value t, F.slice_smooth t, F.periodic t⟩

@[simp] theorem realize_field (F : Family) (m : ℕ) (t : ℝ) :
    realize m (field F t) = realization F m t := rfl

/-- A physical representative of the projected forcing, used for the ideal
instantaneous jumps. The physical applied force itself is still F. -/
def projectedField (F : Family) (t : ℝ) : SmoothField := field (stateFamily F) t

theorem realize_projectedField (F : Family) (m : ℕ) (t : ℝ) :
    realize m (projectedField F t) = projection (m : ℝ) (realize m (field F t)) :=
  state_realization F m t

theorem projectedField_divergence (F : Family) (t : ℝ) (p : Plane) :
    divergence (projectedField F t : Plane → Plane) p = 0 :=
  state_divergence F t p

theorem field_contDiff (F : Family) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => realize m (field F t)) :=
  realization_contDiff F m

theorem projected_contDiff (F : Family) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => projection (m : ℝ) (realize m (field F t))) :=
  ((projection (m : ℝ)).restrictScalars ℝ).contDiff.comp (field_contDiff F m)

/-- The original physical force has a fixed compact-time norm bound,
before applying the Leray projection. -/
theorem exists_physical_force_bound (F : Family) (m : ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ‖realize m (field F t)‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (field_contDiff F m).continuous.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩

/-- Joint physical smoothness supplies the time derivative bound and hence
a Lipschitz constant for the original physical force on the compact interval. -/
theorem exists_physical_force_lipschitz (F : Family) (m : ℕ) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖realize m (field F t) - realize m (field F s)‖ ≤ L * |t - s| := by
  let f : ℝ → Sobolev (m : ℝ) := fun t => realize m (field F t)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := field_contDiff F m
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s hs t ht
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hf.differentiable (by simp) r)
    (fun r hr => (hB r hr).trans (le_max_right 0 B)) hs ht
  simpa only [f, Real.norm_eq_abs] using h

/-- A uniform fixed-force norm bound follows from compactness. -/
theorem exists_force_bound (F : Family) (m : ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ‖projection (m : ℝ) (realize m (field F t))‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (projected_contDiff F m).continuous.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩

/-- The fixed physical force is Lipschitz in every Sobolev order on the
compact interval. Its constant is proved to exist, not supplied. -/
theorem exists_force_lipschitz (F : Family) (m : ℕ) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖projection (m : ℝ) (realize m (field F t)) -
        projection (m : ℝ) (realize m (field F s))‖ ≤ L * |t - s| := by
  let f : ℝ → Sobolev (m : ℝ) :=
    fun t => projection (m : ℝ) (realize m (field F t))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := projected_contDiff F m
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s hs t ht
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hf.differentiable (by simp) r)
    (fun r hr => (hB r hr).trans (le_max_right 0 B)) hs ht
  simpa only [f, Real.norm_eq_abs] using h

/-- Only an actual equation and actual regularity occur in these inputs.
The force may be non-solenoidal; the equation uses its genuine projection. -/
structure Reference (ν T : ℝ) where
  state : ℝ → SmoothField
  force : Family
  divergence : ∀ t ∈ Icc (0 : ℝ) T, ∀ p,
    PhysicalStress.divergence (state t : Plane → Plane) p = 0
  hasDerivAt : ∀ m t, t ∈ Icc (0 : ℝ) T →
    HasDerivAt (fun s => realize m (state s))
      (PhysicalControlReachability.rhs m ν (state t) (field force t)) t

namespace Reference

variable {ν T : ℝ} (v : Reference ν T)

theorem state_continuousOn (m : ℕ) :
    ContinuousOn (fun t => realize m (v.state t)) (Icc (0 : ℝ) T) :=
  fun t ht => (v.hasDerivAt m t ht).continuousAt.continuousWithinAt

theorem state_continuousAt (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousAt (fun s => realize m (v.state s)) t :=
  (v.hasDerivAt m t ht).continuousAt

/-- The fixed reference's high norms on the compact interval are conclusions
of its actual time differentiability. They are independent of every mesh. -/
theorem exists_state_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖realize n (v.state t)‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (v.state_continuousOn n)
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩

theorem state_mem_smoothStates (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    realize m (v.state t) ∈ PhysicalPhaseSpace.smoothStates m :=
  ⟨v.state t, v.divergence t ht, rfl⟩

/-- The same derivative equation in free-drift-plus-projected-force form. -/
theorem hasDerivAt_drift (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun s => realize m (v.state s))
      (SmoothFreeEvolution.rhs m ν (v.state t) +
        projection (m : ℝ) (realize m (field v.force t))) t := by
  have heq : PhysicalControlReachability.rhs m ν (v.state t) (field v.force t) =
      SmoothFreeEvolution.rhs m ν (v.state t) +
        projection (m : ℝ) (realize m (field v.force t)) := by
    unfold PhysicalControlReachability.rhs SmoothFreeEvolution.rhs
    simp only [neg_smul]
    abel
  rw [← heq]
  exact v.hasDerivAt m t ht

theorem equation (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    deriv (fun s => realize m (v.state s)) t +
      ν • ViscousProfiles.viscousSobolev m (v.state t) (smooth _) (periodic _) +
      PhysicalQuadratic.selfConvection m (v.state t) (smooth _) (periodic _) =
      projection (m : ℝ) (realize m (field v.force t)) := by
  rw [(v.hasDerivAt m t ht).deriv]
  unfold PhysicalControlReachability.rhs
  abel

/-- Restriction changes only the interval on which the genuine equation is
required; the physical state and force are exactly the original ones. -/
def restrict (L : ℝ) (hL : L ≤ T) : Reference ν L where
  state := v.state
  force := v.force
  divergence := fun t ht => v.divergence t ⟨ht.1, ht.2.trans hL⟩
  hasDerivAt := fun m t ht => v.hasDerivAt m t ⟨ht.1, ht.2.trans hL⟩

end Reference

end FlowAnalysis.PhysicalForcedReference
