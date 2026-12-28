module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionSigned
public import ControlFoundations.AdjointScalar
public import ControlFoundations.AdjointStable

/-!
# Extension of the scalar vorticity evolution to constants

The signed group on real smooth scalar tests is conjugate to linearized
Euler on mean-free solenoidal velocities via curl and Biot–Savart on the
nonconstant modes. Its restriction to the constant mode is the identity.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionScalarGroup

open Set FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open DistributionSigned AdjointScalar PhysicalMean AdjointMean
open PhysicalQuadratic AdjointStable SmoothVelocityHodge

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

def constant : ℝ →ₗ[ℝ] scalars where
  toFun a := ⟨fun _ => a,contDiff_const,fun _ _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mean_add (q r : scalars) : mean (q + r) = mean q + mean r := by
  rw [← mean_encode,← mean_encode,← mean_encode,map_add]
  exact congrArg Prod.fst (map_add average (encode q) (encode r))

theorem mean_smul (a : ℝ) (q : scalars) : mean (a • q) = a • mean q := by
  rw [← mean_encode,← mean_encode,map_smul]
  exact congrArg Prod.fst (map_smul average a (encode q))

theorem mean_constant (a : ℝ) : mean (constant a) = a := by
  rw [← mean_encode]
  exact congrArg Prod.fst (AutonomousVelocity.physicalMean_constant (a,0))

theorem velocity_constant (a : ℝ) : velocity (constant a) = 0 := by
  apply Eq.symm
  apply velocity_unique _ _ solenoidalFields.zero_mem (map_zero average)
  intro x
  rw [mean_constant]
  change (curl 0 : (ℝ × ℝ) → ℝ) x = a-a
  rw [map_zero,sub_self]
  rfl

variable (Y : SmoothField) (hY : Y ∈ solenoidalFields)

def U (t : ℝ) : scalars →ₗ[ℝ] scalars where
  toFun q := curl (R Y hY t (velocity q)) + constant (mean q)
  map_add' q r := by
    rw [map_add,R_map_add _ _ _ _ _ (velocity_div _) (velocity_div _),map_add,
      mean_add,map_add]
    abel
  map_smul' a q := by
    rw [map_smul,R_map_smul _ _ _ _ _ (velocity_div _),mean_smul,map_smul,map_smul,
      RingHom.id_apply,smul_add]

theorem U_apply (t : ℝ) (q : scalars) :
    U Y hY t q = curl (R Y hY t (velocity q)) + constant (mean q) := rfl

theorem U_velocity (t : ℝ) (q : scalars) :
    velocity (U Y hY t q) = R Y hY t (velocity q) := by
  rw [U_apply,map_add,velocity_constant,add_zero]
  exact biot_curl _ (R_solenoidal _ _ _ _) ((R_mean _ _ _ _).trans (velocity_mean _))

theorem U_mean (t : ℝ) (q : scalars) : mean (U Y hY t q) = mean q := by
  rw [U_apply,mean_add,mean_curl,zero_add,mean_constant]

theorem U_zero (q : scalars) : U Y hY 0 q = q := by
  rw [U_apply,R_zero _ _ _ (velocity_div _)]
  apply Subtype.ext
  funext x
  change (curl (velocity q) : (ℝ × ℝ) → ℝ) x + mean q = _
  rw [curl_velocity,sub_add_cancel]

theorem U_constant (t a : ℝ) : U Y hY t (constant a) = constant a := by
  have hz : R Y hY t 0 = 0 := by
    simpa only [zero_smul] using
      R_map_smul Y hY t 0 0 solenoidalFields.zero_mem
  rw [U_apply,velocity_constant,hz,map_zero,zero_add,mean_constant]

theorem U_add (s t : ℝ) (q : scalars) :
    U Y hY (s+t) q = U Y hY s (U Y hY t q) := by
  rw [U_apply,U_apply Y hY s,U_velocity,U_mean,R_add _ _ _ _ _ (velocity_div _)]

theorem U_inv (t : ℝ) (q : scalars) : U Y hY (-t) (U Y hY t q) = q := by
  rw [← U_add,neg_add_cancel,U_zero]

theorem U_inv_right (t : ℝ) (q : scalars) : U Y hY t (U Y hY (-t) q) = q := by
  rw [← U_add,add_neg_cancel,U_zero]

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

/-- Every available curl remains available for both signs of time. -/
theorem U_preserves (h : Preserves m A)
    (hB : selfConvection m Y (smooth _) (periodic _) ∈ A)
    (hA : realize m Y ∈ A) (t : ℝ) (q : scalars)
    (hq : mean q = 0) (ha : realize m (velocity q) ∈ A) :
    ∃ F : SmoothField, F ∈ solenoidalFields ∧ physicalMean F = 0 ∧
      realize m F ∈ A ∧ curl F = U Y hY t q := by
  refine ⟨R Y hY t (velocity q), R_solenoidal _ _ _ _,(R_mean _ _ _ _).trans
    (velocity_mean _),?_,by rw [U_apply,hq,map_zero,add_zero]⟩
  let hZ := solenoidalFields.smul_mem t hY
  apply h (t • Y) (AdjointEvolution.S _ hZ (velocity q)) hZ
    (scaled_convection _ _ hB) (scaled_realize _ _ hA)
  · rw [AdjointEvolution.S_initial _ _ _ (velocity_div _)]
    exact ha
  · exact fun _ _ => AdjointEvolution.S_solenoidal _ _ _ _
  · exact AdjointEvolution.S_hasDerivAt _ _ _ (velocity_div _)
  · exact (AdjointEvolution.S_mean _ _ _ _).trans (velocity_mean _)

end ControlFoundations.DistributionScalarGroup
