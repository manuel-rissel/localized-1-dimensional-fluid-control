module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointMean
public import FlowAnalysis.SmoothVelocityHodge

/-!
# Scalar vorticity form of the adjoint pairing

The test functions are real smooth periodic scalars on the plane. Biot–Savart
recovers a unique zero-mean solenoidal velocity from the mean-free part of
each scalar. Applied to the curl of a vector test this gives precisely the
physical Leray projection with its constant Fourier mode removed.

The scalar functional obtained by composing a Sobolev functional with this
reconstruction therefore acts on centered vector tests by a scalar curl
pairing and an explicit constant covector.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointScalar

open Set MeasureTheory FlowAnalysis Periodization RealSmoothSobolev PhysicalPhaseSpace
open TorusFourier TorusSobolev GlobalVectorCalculus PhysicalStress PhysicalMean
open PhysicalMeanZeroDensity AutonomousVorticityEvolution SmoothVelocityHodge
open AdjointMean

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

def scalars : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x k, f (x + shift 1 k) = f x}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x k => congrArg₂ (· + ·) (hf.2 x k) (hg.2 x k)⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1,
    fun x k => congrArg (fun z : ℝ => c • z) (hf.2 x k)⟩

def encode : scalars →ₗ[ℝ] SmoothField where
  toFun f := ⟨fun x => ((f : Plane → ℝ) x, 0), f.property.1.prodMk contDiff_const,
    fun x k => Prod.ext (f.property.2 x k) rfl⟩
  map_add' _ _ := Subtype.ext (funext fun _ => Prod.ext rfl (zero_add (0 : ℝ)).symm)
  map_smul' a _ := Subtype.ext (funext fun _ => Prod.ext rfl (smul_zero a (M := ℝ)).symm)

def first : SmoothField →ₗ[ℝ] scalars where
  toFun F := ⟨fun x => ((F : Plane → Plane) x).1, (smooth F).fst,
    fun x k => congrArg Prod.fst (periodic F x k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def curl : SmoothField →ₗ[ℝ] scalars :=
  first.comp RealCurl.smoothOperator

theorem curl_apply (F : SmoothField) (x : Plane) :
    (curl F : Plane → ℝ) x = planarCurl (F : Plane → Plane) x := rfl

theorem encode_curl (F : SmoothField) : encode (curl F) = RealCurl.smoothOperator F := rfl

def mean (f : scalars) : ℝ := ∫ x in cell 1, (f : Plane → ℝ) x

theorem mean_encode (f : scalars) : (physicalMean (encode f)).1 = mean f :=
  physicalMean_fst _ (smooth (encode f)).continuous

theorem mean_curl (F : SmoothField) : mean (curl F) = 0 := by
  rw [← mean_encode,encode_curl,curlField_mean_zero]
  rfl

/-- Real Biot–Savart on scalar tests. -/
def velocity : scalars →ₗ[ℝ] SmoothField := RealBiotSavart.smoothOperator.comp encode

theorem velocity_div (f : scalars) : velocity f ∈ solenoidalFields :=
  RealCurl.physicalBiot_divergence (encode f) (smooth _) (periodic _)

theorem velocity_mean (f : scalars) : physicalMean (velocity f) = 0 :=
  RealCurl.physicalBiot_mean_zero (encode f) (smooth _) (periodic _)

theorem curl_velocity (f : scalars) (x : Plane) :
    (curl (velocity f) : Plane → ℝ) x = (f : Plane → ℝ) x - mean f := by
  rw [← mean_encode]
  exact RealCurl.physicalBiot_curl (encode f) (smooth _) (periodic _) x

theorem velocity_unique (f : scalars) (u : SmoothField) (hu : u ∈ solenoidalFields)
    (hm : physicalMean u = 0)
    (hc : ∀ x, planarCurl u x = (f : Plane → ℝ) x - mean f) :
    u = velocity f :=
  eq_of_divergence_curl_mean _ _ hu (velocity_div f)
    (fun x => (hc x).trans (curl_velocity f x).symm) (hm.trans (velocity_mean f).symm)

theorem curl_constant (a : Plane) : curl (constantField a) = 0 := by
  apply Subtype.ext
  funext x
  rw [curl_apply]
  simp [constantField, planarCurl, directional]

theorem curl_leray (F : SmoothField) : curl (lerayField F) = curl F :=
  Subtype.ext (LinearizedVorticity.planarCurl_smoothLerayPhysical F (smooth _) (periodic _))

theorem curl_corrected (F : SmoothField) : curl (correctedField F) = curl F := by
  rw [correctedField,map_sub,curl_constant,curl_leray,sub_zero]

theorem velocity_curl (F : SmoothField) : velocity (curl F) = correctedField F := by
  rw [← curl_corrected F]
  exact biot_curl _ (correctedField_divergence F) (correctedField_mean F)

theorem velocity_curl_eq_leray (F : SmoothField) :
    velocity (curl F) = lerayField (F - constantField (physicalMean F)) := by
  rw [velocity_curl,correctedField]
  apply realize_injective 0
  rw [map_sub,realize_lerayField,realize_lerayField,map_sub,map_sub,
    projection_realize 0 _ (AutonomousVorticityInvariants.constantField_divergence _)]

theorem corrected_eq_iff (F G : SmoothField) :
    correctedField F = correctedField G ↔ curl F = curl G := by
  constructor
  · intro h
    rw [← curl_corrected F,← curl_corrected G,h]
  · intro h
    rw [← velocity_curl,← velocity_curl,h]

/-- The inverse-curl map gains a derivative in the actual Sobolev norms. -/
theorem velocity_bound (m : ℕ) (f : scalars) :
    ‖realize (m+1) (velocity f)‖ ≤ 2 * ‖realize m (encode f)‖ :=
  RealBiotSavart.smoothOperator_norm_le m (encode f)

variable {ω : Set Torus}

def psi (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) : scalars →ₗ[ℝ] ℝ :=
  L.toLinearMap.comp ((realize m).comp velocity)

/-- The scalar functional is bounded by the Sobolev norm of the actual
scalar, encoded as the first component with the second component zero. -/
theorem psi_bound (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (f : scalars) :
    ‖psi m L f‖ ≤ ‖L‖ * (2 * ‖realize m (encode f)‖) := by
  have hb := RealBiotSavart.sameOrder_norm_le m (ofSmooth m (encode f))
  rw [RealBiotSavart.sameOrder_ofSmooth] at hb
  exact (L.le_opNorm (realize m (velocity f))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem psi_curl (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (F : SmoothField) :
    psi m L (curl F) = L (realize m (correctedField F)) := by
  change L (realize m (velocity (curl F))) = _
  rw [velocity_curl]

theorem zero_constant (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (a : Plane) :
    psi m L (curl (constantField a)) = 0 := by
  rw [curl_constant,map_zero]

def ell (d : NormalizedLocalizedBump.Data ω) (m : ℕ) (L : Sobolev (m:ℝ) →L[ℝ] ℝ) :
    Plane →ₗ[ℝ] ℝ :=
  (psi m L).comp (curl.comp (bump d))

theorem ell_apply (d : NormalizedLocalizedBump.Data ω) (m : ℕ)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (a : Plane) :
    ell d m L a = L (realize m (lerayField (bump d a) - constantField a)) := by
  change psi m L (curl (bump d a)) = _
  rw [psi_curl,correctedField,mean_bump]

/-- Exact adjoint pairing for arbitrary vector tests, with the localized
mean subtraction separated from the scalar functional. -/
theorem pairing (d : NormalizedLocalizedBump.Data ω) (m : ℕ)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ) (F : SmoothField) :
    L (realize m (lerayField (center d F))) =
      psi m L (curl F) - ell d m L (physicalMean F) := by
  have h := psi_curl m L (center d F)
  rw [correctedField,mean_center,map_zero,sub_zero] at h
  rw [← h,center_eq,map_sub,map_sub]
  rfl

end ControlFoundations.AdjointScalar
