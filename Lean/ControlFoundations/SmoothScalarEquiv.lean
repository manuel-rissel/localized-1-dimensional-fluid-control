module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothScalarTopology
public import ControlFoundations.DistributionRepresentation
public import ControlFoundations.DistributionScalarBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Uniform derivatives and the scalar evolution in the smooth topology

Convergence in the scalar topology is exactly uniform convergence of every
derivative on a fundamental cell. Its continuous linear functionals are
precisely the finite-order periodic distributions. The signed scalar group
acts continuously, and its time difference quotients converge to the scalar
Euler generator in this same topology.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothScalarTopology

open Filter FlowAnalysis TorusSobolev RealSmoothSobolev PhysicalPhaseSpace
open AdjointScalar DistributionAction DistributionScalarGroup
open PhysicalMean PhysicalMeanZeroDensity AutonomousVorticityEvolution
open PhysicalQuadratic AdjointStable
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

/-- A single scalar Sobolev seminorm controls the derivatives up to order k. -/
theorem test_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : scalars, TestBound k q (C * p (k+2) q) := by
  choose C hC h using derivative_bound
  refine ⟨∑ j ∈ Finset.range (k+1), C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro q j hj x _
  rw [← derivative_norm,p_apply]
  refine (h j (encode q) x).trans ?_
  exact mul_le_mul
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (PhysicalFreeBounds.realize_norm_mono (show 2+j ≤ k+2 by omega) _)
    (norm_nonneg _) (Finset.sum_nonneg fun i _ => hC i)

theorem continuous_iff_order (D : scalars →ₗ[ℝ] ℝ) :
    Continuous D ↔ ∃ k, OrderAtMost k D := by
  refine ⟨order_of_continuous D,?_⟩
  rintro ⟨k,B,hB,h⟩
  obtain ⟨C,hC,hc⟩ := test_bound k
  apply continuous_of_bound D (k+2) (B*C) (mul_nonneg hB hC)
  intro q
  rw [mul_assoc]
  exact h q _ (mul_nonneg hC (norm_nonneg _)) (hc q)

variable {ι : Type*} {l : Filter ι} (u : ι → scalars) (q : scalars)

/-- The topology is exactly uniform convergence of all derivatives. -/
theorem tendsto_iff_testBound :
    Tendsto u l (𝓝 q) ↔ ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l, TestBound k (u i - q) ε := by
  rw [withSeminorms.tendsto_nhds]
  constructor
  · intro h k ε hε
    obtain ⟨C,hC,hc⟩ := test_bound k
    obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε C
    filter_upwards [h (k+2) δ hδ] with i hi
    intro j hj x hx
    exact (hc (u i - q) j hj x hx).trans
      ((mul_le_mul_of_nonneg_left hi.le hC).trans hsmall.le)
  · intro h k ε hε
    obtain ⟨δ,hδ,hsmall⟩ :=
      exists_pos_mul_lt hε (Real.sqrt (6 * 3 ^ k * ((k:ℝ)+1)))
    filter_upwards [h k δ hδ] with i hi
    exact lt_of_le_of_lt (sobolev_bound k _ δ hδ.le hi) hsmall

theorem tendsto_iff_sobolev :
    Tendsto u l (𝓝 q) ↔
      ∀ k, Tendsto (fun i => realize k (encode (u i))) l (𝓝 (realize k (encode q))) := by
  rw [withSeminorms.tendsto_nhds]
  simp only [Metric.tendsto_nhds,dist_eq_norm,p_apply,map_sub]

variable (Y : SmoothField) (hY : Y ∈ solenoidalFields)

theorem continuous_U (t : ℝ) : Continuous (U Y hY t) := by
  apply WithSeminorms.continuous_of_continuous_comp withSeminorms
  intro m
  obtain ⟨C,hC,h⟩ := U_bound Y hY m |t|
  exact (continuous_of_bound (((realize m).comp encode).comp (U Y hY t))
    m C hC (h t le_rfl)).norm

theorem continuous_orbit (q : scalars) : Continuous (fun t => U Y hY t q) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (tendsto_iff_sobolev _ _).mpr
  intro k
  exact (U_hasDerivAt Y hY q k t).continuousAt

/-- Negative transport by Y and the nonlocal linearized term. -/
def generator (Y : SmoothField) (f : scalars) : scalars :=
  -(DistributionCancel.transport Y f + DistributionCancel.transport (velocity f) (curl Y))

/-- Difference quotients converge to the generator in C∞. -/
theorem generator_limit (q : scalars) (t : ℝ) :
    Tendsto (slope (fun s => U Y hY s q) t) (𝓝[≠] t)
      (𝓝 (generator Y (U Y hY t q))) := by
  apply (tendsto_iff_sobolev _ _).mpr
  intro k
  have h := (scalar_generator Y hY q k t).tendsto_slope
  have he : (fun s => realize k (encode (slope (fun r => U Y hY r q) t s))) =
      slope (fun r => realize k (encode (U Y hY r q))) t := by
    funext s
    rw [slope_def_module,slope_def_module,map_smul,map_smul,map_sub,map_sub]
  rw [he]
  exact h

/-- The weak derivative for every element of the continuous scalar dual,
obtained by taking the functional through the C∞ limit. -/
theorem transpose_derivative (D : scalars →ₗ[ℝ] ℝ) (hD : Continuous D)
    (q : scalars) (t : ℝ) :
    HasDerivAt (fun s => D (U Y hY s q)) (D (generator Y (U Y hY t q))) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have he : slope (fun s => D (U Y hY s q)) t =
      D ∘ slope (fun s => U Y hY s q) t := by
    funext s
    rw [Function.comp_apply,slope_def_module,slope_def_module,map_smul,map_sub]
  rw [he]
  exact (hD.tendsto _).comp (generator_limit Y hY q t)

/-- Each signed time acts by a continuous linear automorphism. -/
def U_equiv (t : ℝ) : scalars ≃L[ℝ] scalars where
  toLinearMap := U Y hY t
  invFun := U Y hY (-t)
  left_inv := U_inv Y hY t
  right_inv := U_inv_right Y hY t
  continuous_toFun := continuous_U _ _ _
  continuous_invFun := continuous_U _ _ _

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- The kernel and preimage description agrees with the available curls. -/
theorem mem_Z_iff_curl (q : scalars) :
    q ∈ Z A ↔ ∃ F : SmoothField, F ∈ solenoidalFields ∧ physicalMean F = 0 ∧
      realize m F ∈ A ∧ curl F = q := by
  rw [mem_Z]
  constructor
  · rintro ⟨hz,ha⟩
    refine ⟨velocity q,velocity_div _,velocity_mean _,ha,?_⟩
    apply Subtype.ext
    funext x
    exact (curl_velocity q x).trans (by rw [hz,sub_zero])
  rintro ⟨F,hF,hz,ha,rfl⟩
  refine ⟨mean_curl _,?_⟩
  rw [velocity_curl,correctedField,hz,map_zero,sub_zero,realize_lerayField,
    projection_realize m F hF]
  exact ha

variable (h : Preserves m A)
    (hB : selfConvection m Y (smooth _) (periodic _) ∈ A) (ha : realize m Y ∈ A)

include h hB ha in
theorem U_mem_Z_iff (t : ℝ) (q : scalars) : U Y hY t q ∈ Z A ↔ q ∈ Z A := by
  have hp (s : ℝ) (f : scalars) (hf : f ∈ Z A) : U Y hY s f ∈ Z A := by
    obtain ⟨hz,hf'⟩ := (mem_Z f).mp hf
    exact (mem_Z_iff_curl _).mpr (U_preserves Y hY h hB ha s f hz hf')
  refine ⟨fun hq => ?_,hp t q⟩
  have hi := hp (-t) _ hq
  rwa [U_inv] at hi

include h hB ha in
/-- The transpose stays in the continuous annihilator at every signed time. -/
theorem transpose_annihilates (D : scalars →ₗ[ℝ] ℝ) (hD : Continuous D)
    (hann : ∀ q ∈ Z A, D q = 0) (t : ℝ) :
    Continuous (D.comp (U Y hY t)) ∧ ∀ q ∈ Z A, (D.comp (U Y hY t)) q = 0 :=
  ⟨hD.comp (continuous_U Y hY t),fun q hq =>
    hann _ ((U_mem_Z_iff Y hY h hB ha t q).mpr hq)⟩

end ControlFoundations.SmoothScalarTopology
