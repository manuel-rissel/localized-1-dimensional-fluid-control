module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference
public import FlowAnalysis.PhysicalControlMomentum

@[expose] public section

/-!
# An explicit physical Navier--Stokes reference between two endpoints

The affine physical path between two smooth periodic solenoidal velocities
is an actual forced Navier--Stokes solution for its explicitly defined
force: its time derivative plus viscosity plus its physical self transport.
This construction uses no solution-existence theorem.

The force is jointly smooth in time and space. If the endpoints have the
same physical mean, the actual force has zero physical mean, and its Leray
projection has a smooth solenoidal zero-mean physical representative in
every Sobolev order. No availability or control conclusion is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalAffineReference

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic CoreTransportSobolev
open ViscousProfiles PhysicalPhaseSpace PhysicalForcedReference
open CanonicalLinearizedProjection PhysicalMean PhysicalControlMomentum

abbrev Plane := ℝ × ℝ

def laplacian (u : SmoothField) : SmoothField :=
  ⟨negativeLaplacian u, negativeLaplacian_contDiff (smooth u),
    negativeLaplacian_periodic (periodic u)⟩

def convection (u v : SmoothField) : SmoothField :=
  ⟨transport u v, transport_contDiff (smooth u) (smooth v),
    transport_periodic (periodic u) (periodic v)⟩

private theorem laplacian_add (u v : SmoothField) :
    laplacian (u + v) = laplacian u + laplacian v :=
  Subtype.ext (negativeLaplacian_add (smooth u) (smooth v))

private theorem laplacian_smul (c : ℝ) (u : SmoothField) :
    laplacian (c • u) = c • laplacian u :=
  Subtype.ext (negativeLaplacian_smul (smooth u) c)

private theorem convection_add_left (u v w : SmoothField) :
    convection (u + v) w = convection u w + convection v w :=
  Subtype.ext (funext (transport_add_left u v w))

private theorem convection_add_right (u v w : SmoothField) :
    convection u (v + w) = convection u v + convection u w :=
  Subtype.ext (funext (transport_add_right
    ((smooth v).differentiable (by simp)) ((smooth w).differentiable (by simp))))

private theorem convection_smul_left (c : ℝ) (u v : SmoothField) :
    convection (c • u) v = c • convection u v :=
  Subtype.ext (funext (transport_smul_left u v c))

private theorem convection_smul_right (c : ℝ) (u v : SmoothField) :
    convection u (c • v) = c • convection u v :=
  Subtype.ext (funext (transport_smul_right ((smooth v).differentiable (by simp)) c))

/-- The physical affine path, defined for every real time. -/
def state (T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) : SmoothField :=
  u₀ + (t / T) • (u₁ - u₀)

/-- Its actual constant physical time derivative. -/
def velocity (T : ℝ) (u₀ u₁ : SmoothField) : SmoothField :=
  T⁻¹ • (u₁ - u₀)

theorem state_joint_smooth (T : ℝ) (u₀ u₁ : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (state T u₀ u₁ q.1 : Plane → Plane) q.2) :=
  ((smooth u₀).comp contDiff_snd).add
    ((contDiff_fst.div_const T).smul ((smooth (u₁ - u₀)).comp contDiff_snd))

theorem state_physical_hasDerivAt (T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) (p : Plane) :
    HasDerivAt (fun r => (state T u₀ u₁ r : Plane → Plane) p)
      ((velocity T u₀ u₁ : Plane → Plane) p) t := by
  change HasDerivAt (fun r => (u₀ : Plane → Plane) p +
    (r / T) • ((u₁ : Plane → Plane) p - (u₀ : Plane → Plane) p))
    (T⁻¹ • ((u₁ : Plane → Plane) p - (u₀ : Plane → Plane) p)) t
  simpa only [id_eq, one_div] using
    (((hasDerivAt_id t).div_const T).smul_const
      ((u₁ : Plane → Plane) p - (u₀ : Plane → Plane) p)).const_add ((u₀ : Plane → Plane) p)

/-- The literal forcing before any projection. -/
def force (ν T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) : SmoothField :=
  velocity T u₀ u₁ + ν • laplacian (state T u₀ u₁ t) +
    convection (state T u₀ u₁ t) (state T u₀ u₁ t)

/-- A finite polynomial expansion proves joint physical smoothness without
assuming temporal regularity of an abstract derivative operator. -/
theorem force_expansion (ν T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) :
    force ν T u₀ u₁ t =
      velocity T u₀ u₁ + ν • (laplacian u₀ + (t / T) • laplacian (u₁ - u₀)) +
        (convection u₀ u₀ + (t / T) • convection u₀ (u₁ - u₀) +
          (t / T) • convection (u₁ - u₀) u₀ +
          (t / T) ^ 2 • convection (u₁ - u₀) (u₁ - u₀)) := by
  simp only [force, state, laplacian_add, laplacian_smul,
    convection_add_left, convection_add_right, convection_smul_left,
    convection_smul_right, smul_add, smul_smul, pow_two]
  abel

theorem force_joint_smooth (ν T : ℝ) (u₀ u₁ : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
      (force ν T u₀ u₁ q.1 : Plane → Plane) q.2) := by
  simp_rw [force_expansion]
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => q.1 / T) :=
    contDiff_fst.div_const T
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane =>
    (velocity T u₀ u₁ : Plane → Plane) q.2 +
      ν • ((laplacian u₀ : Plane → Plane) q.2 +
        (q.1 / T) • (laplacian (u₁ - u₀) : Plane → Plane) q.2) +
      ((convection u₀ u₀ : Plane → Plane) q.2 +
        (q.1 / T) • (convection u₀ (u₁ - u₀) : Plane → Plane) q.2 +
        (q.1 / T) • (convection (u₁ - u₀) u₀ : Plane → Plane) q.2 +
        (q.1 / T) ^ 2 • (convection (u₁ - u₀) (u₁ - u₀) : Plane → Plane) q.2))
  exact (((smooth _).comp contDiff_snd).add
    (contDiff_const.fun_smul (((smooth _).comp contDiff_snd).add
      (ht.fun_smul ((smooth _).comp contDiff_snd))))).add
    (((((smooth _).comp contDiff_snd).add
      (ht.fun_smul ((smooth _).comp contDiff_snd))).add
      (ht.fun_smul ((smooth _).comp contDiff_snd))).add
      ((ht.pow 2).fun_smul ((smooth _).comp contDiff_snd)))

def family (ν T : ℝ) (u₀ u₁ : SmoothField) : Family where
  value t := (force ν T u₀ u₁ t : Plane → Plane)
  smooth := force_joint_smooth ν T u₀ u₁
  periodic t := periodic (force ν T u₀ u₁ t)

@[simp] theorem field_family (ν T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) :
    field (family ν T u₀ u₁) t = force ν T u₀ u₁ t := rfl

@[simp] theorem state_initial (T : ℝ) (u₀ u₁ : SmoothField) :
    state T u₀ u₁ 0 = u₀ := by simp only [state, zero_div, zero_smul, add_zero]

theorem state_terminal (T : ℝ) (u₀ u₁ : SmoothField) (hT : T ≠ 0) :
    state T u₀ u₁ T = u₁ := by
  rw [state, div_self hT, one_smul]
  abel

theorem state_divergence (T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) (t : ℝ) :
    ∀ p, divergence (state T u₀ u₁ t : Plane → Plane) p = 0 :=
  solenoidalFields.add_mem h₀ (solenoidalFields.smul_mem _ (solenoidalFields.sub_mem h₁ h₀))

theorem velocity_divergence (T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) :
    ∀ p, divergence (velocity T u₀ u₁ : Plane → Plane) p = 0 :=
  solenoidalFields.smul_mem _ (solenoidalFields.sub_mem h₁ h₀)

theorem state_hasDerivAt (m : ℕ) (T : ℝ) (u₀ u₁ : SmoothField) (t : ℝ) :
    HasDerivAt (fun r => realize m (state T u₀ u₁ r))
      (realize m (velocity T u₀ u₁)) t := by
  simpa only [state, velocity, map_add, map_smul, id_eq, one_div] using
    (((hasDerivAt_id t).div_const T).smul_const (realize m (u₁ - u₀))).const_add
      (realize m u₀)

/-- Projection of the literal physical force is exactly the sum of the
genuine time derivative, viscosity and projected self convection. -/
theorem projected_force (m : ℕ) (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) (t : ℝ) :
    projection (m : ℝ) (realize m (force ν T u₀ u₁ t)) =
      realize m (velocity T u₀ u₁) +
        ν • viscousSobolev m (state T u₀ u₁ t) (smooth _) (periodic _) +
        selfConvection m (state T u₀ u₁ t) (smooth _) (periodic _) := by
  simp only [force, map_add, map_smul]
  rw [projection_realize m (velocity T u₀ u₁) (velocity_divergence T u₀ u₁ h₀ h₁)]
  have hs : projection (m : ℝ) (ν • realize m (laplacian (state T u₀ u₁ t))) =
      ν • projection (m : ℝ) (realize m (laplacian (state T u₀ u₁ t))) :=
    ((projection (m : ℝ)).restrictScalars ℝ).map_smul ν _
  rw [hs]
  have hl : projection (m : ℝ) (realize m (laplacian (state T u₀ u₁ t))) =
      viscousSobolev m (state T u₀ u₁ t) (smooth _) (periodic _) :=
    projection_viscousSobolev m (state T u₀ u₁ t) (smooth _) (periodic _)
      (state_divergence T u₀ u₁ h₀ h₁ t)
  rw [hl]
  rfl

theorem rhs_eq_velocity (m : ℕ) (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) (t : ℝ) :
    PhysicalControlReachability.rhs m ν (state T u₀ u₁ t) (force ν T u₀ u₁ t) =
      realize m (velocity T u₀ u₁) := by
  rw [PhysicalControlReachability.rhs, projected_force m ν T u₀ u₁ h₀ h₁ t]
  abel

/-- An actual physical forced reference constructed explicitly, with no
well-posedness or control assumption. -/
def reference (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) : Reference ν T where
  state := state T u₀ u₁
  force := family ν T u₀ u₁
  divergence t _ := state_divergence T u₀ u₁ h₀ h₁ t
  hasDerivAt m t _ := by
    rw [field_family, rhs_eq_velocity m ν T u₀ u₁ h₀ h₁ t]
    exact state_hasDerivAt m T u₀ u₁ t

@[simp] theorem reference_initial (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) :
    (reference ν T u₀ u₁ h₀ h₁).state 0 = u₀ := state_initial T u₀ u₁

theorem reference_terminal (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0) (hT : T ≠ 0) :
    (reference ν T u₀ u₁ h₀ h₁).state T = u₁ := state_terminal T u₀ u₁ hT

theorem velocity_mean_zero (T : ℝ) (u₀ u₁ : SmoothField)
    (hmean : physicalMean (u₁ : Plane → Plane) = physicalMean (u₀ : Plane → Plane)) :
    physicalMean (velocity T u₀ u₁ : Plane → Plane) = 0 := by
  change (∫ p in Periodization.cell 1, T⁻¹ •
    ((u₁ : Plane → Plane) p - (u₀ : Plane → Plane) p)) = 0
  rw [MeasureTheory.integral_smul]
  change T⁻¹ • physicalMean (fun p => (u₁ : Plane → Plane) p - (u₀ : Plane → Plane) p) = 0
  rw [physicalMean_sub u₁ u₀ (smooth u₁).continuous (smooth u₀).continuous,
    hmean, sub_self, smul_zero]

/-- Equality of the physical endpoint means implies zero mean of the
actual applied force, before its Leray projection. -/
theorem force_mean_zero (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0)
    (hmean : physicalMean (u₁ : Plane → Plane) = physicalMean (u₀ : Plane → Plane))
    (t : ℝ) : physicalMean (force ν T u₀ u₁ t : Plane → Plane) = 0 := by
  apply (momentum_realize_zero_iff 0 _).mp
  rw [← momentum_rhs 0 ν (state T u₀ u₁ t) (force ν T u₀ u₁ t)
    (state_divergence T u₀ u₁ h₀ h₁ t), rhs_eq_velocity 0 ν T u₀ u₁ h₀ h₁ t]
  exact (momentum_realize_zero_iff 0 _).mpr (velocity_mean_zero T u₀ u₁ hmean)

theorem projected_force_mean_zero (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0)
    (hmean : physicalMean (u₁ : Plane → Plane) = physicalMean (u₀ : Plane → Plane))
    (t : ℝ) : physicalMean (projectedField (family ν T u₀ u₁) t : Plane → Plane) = 0 := by
  apply (momentum_realize_zero_iff 0 _).mp
  rw [realize_projectedField, momentum_projection, field_family]
  exact (momentum_realize_zero_iff 0 _).mpr (force_mean_zero ν T u₀ u₁ h₀ h₁ hmean t)

/-- The projected force has one actual smooth solenoidal zero-mean
physical representative, whose realization is correct at every order. -/
theorem exists_projected_force (ν T : ℝ) (u₀ u₁ : SmoothField)
    (h₀ : ∀ p, divergence (u₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, divergence (u₁ : Plane → Plane) p = 0)
    (hmean : physicalMean (u₁ : Plane → Plane) = physicalMean (u₀ : Plane → Plane))
    (t : ℝ) : ∃ w : SmoothField,
      (∀ p, divergence (w : Plane → Plane) p = 0) ∧
      physicalMean (w : Plane → Plane) = 0 ∧
      ∀ m : ℕ, realize m w = projection (m : ℝ)
        (realize m (field (reference ν T u₀ u₁ h₀ h₁).force t)) := by
  refine ⟨projectedField (family ν T u₀ u₁) t,
    projectedField_divergence _ _, projected_force_mean_zero ν T u₀ u₁ h₀ h₁ hmean t, ?_⟩
  intro m
  exact realize_projectedField (family ν T u₀ u₁) m t

end FlowAnalysis.PhysicalAffineReference
