module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionFiniteOrder
public import FlowAnalysis.PhysicalFreeBounds
public import FlowAnalysis.Separation

/-!
# The smooth scalar topology and separation of available curls

We equip the periodic scalar tests with all integer Sobolev seminorms.
The estimates comparing these seminorms with uniform derivative bounds
identify the continuous dual with finite-order distributions. Separation
takes place on the scalar tests themselves. The fixed velocity Sobolev
order enters only in the definition of the closed space of available curls.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothScalarTopology

open Set FlowAnalysis TorusSobolev RealSmoothSobolev PhysicalMean PhysicalMeanZeroDensity
open AdjointScalar AdjointMean DistributionAction
open scoped NNReal

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

/-- All Sobolev orders on a periodic scalar, using the isometric first-coordinate
embedding into vector-valued functions. -/
def p : SeminormFamily ℝ scalars ℕ :=
  fun n => (normSeminorm ℝ (Sobolev (n:ℝ))).comp ((realize n).comp encode)

theorem p_apply (n : ℕ) (q : scalars) : p n q = ‖realize n (encode q)‖ := rfl

/-- Scoped to keep the topology explicit when passing between smooth tests
and the ambient product of copies of the real line. -/
scoped instance (priority := high) smoothTopology : TopologicalSpace (↥scalars) :=
  p.moduleFilterBasis.topology

theorem withSeminorms : WithSeminorms p := ⟨rfl⟩

scoped instance (priority := high) topAdd : IsTopologicalAddGroup (↥scalars) :=
  withSeminorms.isTopologicalAddGroup

scoped instance (priority := high) topSMul : ContinuousSMul ℝ (↥scalars) :=
  withSeminorms.continuousSMul

scoped instance (priority := high) locallyConvex : LocallyConvexSpace ℝ (↥scalars) :=
  withSeminorms.toLocallyConvexSpace

scoped instance (priority := high) firstCountable : FirstCountableTopology (↥scalars) :=
  withSeminorms.firstCountableTopology

scoped instance (priority := high) separated : T1Space (↥scalars) := by
  apply withSeminorms.T1_of_separating
  intro x hx
  refine ⟨0, ?_⟩
  rw [p_apply]
  intro hn
  have h : realize 0 (encode x) = 0 := norm_eq_zero.mp hn
  rw [← map_zero (realize 0)] at h
  have he := (realize_injective 0) h
  apply hx
  change first (encode x) = 0
  rw [he,map_zero]

theorem continuous_of_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : scalars →ₗ[ℝ] F) (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ q, ‖f q‖ ≤ C * ‖realize m (encode q)‖) : Continuous f := by
  apply WithSeminorms.continuous_normedSpace_rng F withSeminorms
  refine ⟨{m}, ⟨C,hC⟩, ?_⟩
  rw [Finset.sup_singleton]
  exact hb

theorem continuous_embed (m : ℕ) : Continuous (fun q : scalars => realize m (encode q)) := by
  apply continuous_of_bound ((realize m).comp encode) m 1 zero_le_one
  intro q
  rw [one_mul]
  exact le_rfl

/-- Continuity of inverse curl from the smooth topology to each fixed order. -/
theorem continuous_velocity (m : ℕ) :
    Continuous (fun q : scalars => realize m (velocity q)) := by
  apply continuous_of_bound ((realize m).comp velocity) m 2 zero_le_two
  intro q
  exact (PhysicalFreeBounds.realize_norm_mono (Nat.le_succ m) _).trans (velocity_bound m q)

theorem continuous_mean : Continuous AdjointScalar.mean := by
  have h := ((realMean 0).continuous.comp (continuous_embed 0)).fst
  have he : AdjointScalar.mean = fun q : scalars => (realMean 0 (realize 0 (encode q))).1 := by
    funext q
    rw [realMean_realize,mean_encode]
  rw [he]
  exact h

/-- A continuous linear functional is controlled by a single (possibly high)
Sobolev seminorm. The maximum of finitely many indices suffices by monotonicity. -/
theorem sobolev_of_continuous (D : scalars →ₗ[ℝ] ℝ) (hD : Continuous D) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖D q‖ ≤ C * ‖realize n (encode q)‖ := by
  obtain ⟨s,C,_,hc⟩ :=
    Seminorm.bound_of_continuous withSeminorms ((normSeminorm ℝ ℝ).comp D) hD.norm
  let n := s.sup id
  have hs : s.sup p ≤ p n := by
    refine Finset.sup_le (fun i hi q => ?_)
    exact PhysicalFreeBounds.realize_norm_mono (show i ≤ n from Finset.le_sup (f := id) hi) _
  refine ⟨n,C,C.coe_nonneg,fun q => ?_⟩
  exact (hc q).trans (mul_le_mul_of_nonneg_left (hs q) C.coe_nonneg)

theorem order_of_continuous (D : scalars →ₗ[ℝ] ℝ) (hD : Continuous D) :
    ∃ k, OrderAtMost k D := by
  obtain ⟨k,C,hC,h⟩ := sobolev_of_continuous D hD
  refine ⟨k,C * Real.sqrt (6 * 3 ^ k * ((k:ℝ)+1)), by positivity, ?_⟩
  intro q M hM hq
  rw [mul_assoc]
  exact (h q).trans (mul_le_mul_of_nonneg_left (sobolev_bound k q M hM hq) hC)

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The available vorticities form a closed subspace of the smooth scalar tests. -/
def Z (A : Submodule ℝ (Sobolev (m:ℝ))) : Submodule ℝ scalars :=
  LinearMap.ker ((LinearMap.fst ℝ ℝ ℝ).comp (average.comp encode)) ⊓
    A.comap ((realize m).comp velocity)

theorem mem_Z (q : scalars) :
    q ∈ Z A ↔ AdjointScalar.mean q = 0 ∧ realize m (velocity q) ∈ A := by
  rw [← mean_encode]
  rfl

theorem isClosed_Z (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) :
    IsClosed (Z A : Set (↥scalars)) := by
  have he : (Z A : Set (↥scalars)) = {q | AdjointScalar.mean q = 0} ∩
      (fun q : scalars => realize m (velocity q)) ⁻¹' (A : Set (Sobolev (m:ℝ))) :=
    Set.ext mem_Z
  rw [he]
  exact (isClosed_eq continuous_mean continuous_const).inter (hA.preimage (continuous_velocity m))

/-- Hahn–Banach on smooth scalar tests, with unrestricted continuous dual. -/
theorem mem_iff_continuous (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (q : scalars) :
    (AdjointScalar.mean q = 0 ∧ realize m (velocity q) ∈ A) ↔
    ∀ D : scalars →ₗ[ℝ] ℝ, Continuous D →
      (∀ ζ : scalars, AdjointScalar.mean ζ = 0 → realize m (velocity ζ) ∈ A → D ζ = 0) →
      D q = 0 := by
  constructor
  · exact fun hq _ _ h => h q hq.1 hq.2
  rw [← mem_Z]
  intro hann
  by_contra hx
  obtain ⟨L,a,hu,hs⟩ := geometric_hahn_banach_closed_point (Z A).convex (isClosed_Z hA) hx
  have ha : 0 < a := by simpa only [map_zero] using hu 0 (Z A).zero_mem
  apply (ne_of_gt (lt_trans ha hs))
  apply hann L.toLinearMap L.continuous
  intro ζ hz hav
  change L ζ = 0
  by_contra hne
  have hζ : ζ ∈ Z A := (mem_Z ζ).mpr ⟨hz,hav⟩
  have hb := hu (((a + 1) / L ζ) • ζ) ((Z A).smul_mem _ hζ)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne] at hb
  linarith

/-- The same separation criterion with the concrete periodic derivative bounds. -/
theorem mem_iff (hA : IsClosed (A : Set (Sobolev (m:ℝ)))) (q : scalars) :
    (AdjointScalar.mean q = 0 ∧ realize m (velocity q) ∈ A) ↔
    ∀ D : scalars →ₗ[ℝ] ℝ, (∃ k, OrderAtMost k D) →
      (∀ ζ : scalars, AdjointScalar.mean ζ = 0 → realize m (velocity ζ) ∈ A → D ζ = 0) →
      D q = 0 := by
  constructor
  · exact fun hq _ _ h => h q hq.1 hq.2
  intro h
  apply (mem_iff_continuous hA q).mpr
  exact fun D hD => h D (order_of_continuous D hD)

end ControlFoundations.SmoothScalarTopology
