module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Disk
public import ScalarForcing.Stress
public import ScalarForcing.SpareMotion

/-!
# The disk argument with a common auxiliary field

The same field is added to every small vortex.
Stationarity of the *sums* suffices to cancel this field from the
mixed interaction. Neither the auxiliary field nor the small vortex
is assumed available by itself.

Two lens directions give the isotropic Hessian relation in the
disk. At this stage there is a fourth moment condition. If a
single available, balanced vorticity has nonzero quadratic moment,
then that condition drops out and all projected local forces of zero
mean become available.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open CircularReduction ForcedGeometry PhysicalPhaseSpace
open TranslatedInteractions PhysicalTranslatedInteractions LensRotation
open LocalMoments DistributionRigidity LocalSeeds DistributionAffine AdjointScalar
open DistributionVortex DistributionAffine2D KillingRigidity Disk
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {a : ℝ}


/-- The interaction depends only on the difference of two stationary
fields. The common field disappears before the lens limit. -/
theorem spare_interaction (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : SpareMotion A ha) (p q : ℝ × ℝ)
    (hp : ‖RotationPlane.E p‖ < a/100)
    (hq : ‖RotationPlane.E q‖ < a/100) :
    LocalInteraction.interaction m (centeredField (show 0 < a/1000 by positivity) p)
      (centeredField (show 0 < a/1000 by positivity) q) ∈ A := by
  have hR : 0 < a/1000 := by positivity
  have hsmall : 2*(a/1000) < 1 := by linarith
  obtain ⟨P,hP⟩ := hm
  obtain ⟨hdu,hu,hau⟩ := hP p hp
  obtain ⟨hdv,hv,hav⟩ := hP q hq
  rw [← LocalInteraction.interaction_eq_of_equal_difference m _ _ _ _ hu hv
    (centeredField_stationary m hR hsmall p) (centeredField_stationary m hR hsmall q)
    (by abel)]
  exact H.mixed _ _ hdu hdv hu hv hau hav

/-- Only these interactions enter the shrinking lens argument. They
also follow by polarizing the local convection condition on a larger disk. -/
def LensPairs (A : Submodule ℝ (Sobolev (m:ℝ))) {a : ℝ} (ha : 0 < a) : Prop :=
  ∀ p q : ℝ × ℝ, ‖RotationPlane.E p‖ < a/100 → ‖RotationPlane.E q‖ < a/100 →
    LocalInteraction.interaction m (centeredField (show 0 < a/1000 by positivity) p)
      (centeredField (show 0 < a/1000 by positivity) q) ∈ A

theorem SpareMotion.pairs {ha : 0 < a} (hm : SpareMotion A ha) (H : Rules A) (hs : a < 1/10) :
    LensPairs A ha :=
  spare_interaction H ha hs hm

/-- Every rotation of the limiting lens is available for every test
supported in the whole disk. -/
theorem spare_limit_mem (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (u : Circle) (φ : localTests (region a)) :
    SobolevLocalForcing.forcing m (region a) (stress u φ) ∈ A := by
  let R := a/1000
  have hR : 0 < R := by unfold R; positivity
  let η : ℕ → ℝ := fun n => (R/8) * (1/((n : ℝ)+1))
  have hη : ∀ n, 0 < η n ∧ η n < R/4 := by
    intro n
    have hle : η n ≤ R/8 := by
      dsimp [η]
      rw [mul_one_div]
      exact div_le_self (by positivity) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
    exact ⟨by dsimp [η]; positivity, lt_of_le_of_lt hle (by linarith)⟩
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R/8)
  apply LensLocalForcing.limitStress_mem m u (region a) hR hη hηlim A H.closed φ
  intro i
  have hn := rotation_opNorm_le_two u
  have hp := PeriodicVortices.packetRadius_le_uniform u hR (hη i).1 (hη i).2
  have hsmall : 2 * PeriodicVortices.packetRadius u R (η i) < 1 := by
    have hh : PeriodicVortices.packetRadius u R (η i) ≤ 3*R := by nlinarith
    unfold R at hh ⊢
    linarith
  apply LensBochner.projectedLens_mem_of_interactions m u hR (η i)
    hsmall φ.property.1 ((φ : SchwartzMap (ℝ × ℝ) ℝ).smooth ⊤) A H.closed
  intro z hz
  have ht : ‖RotationPlane.E z‖ < a/200 := φ.property.2 (subset_tsupport _ hz)
  let d := lensDisplacement u R (η i)
  have hd : ‖d‖ ≤ 2*R :=
    (lensDisplacement_norm_le u hR (hη i).1 (hη i).2).trans
      (mul_le_mul_of_nonneg_right hn hR.le)
  have hd' := Geometry.complex_norm_le_two d
  have hl : ‖RotationPlane.E (z-d)‖ < a/100 := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans_lt (by unfold R at hd; linarith)
  have hr : ‖RotationPlane.E (z+d)‖ < a/100 := by
    rw [map_add]
    exact (norm_add_le _ _).trans_lt (by unfold R at hd; linarith)
  rw [projectedMixedInteraction_eq_physical]
  exact hm _ _ hl hr

/-- A symmetric local stress with three independently chosen entries.
The proof uses two directions of the shrinking lens. -/
theorem symmetric_stresses (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (f g h : localTests (region a)) :
    SobolevLocalForcing.forcing m (region a) (stressDiv f g h) ∈ A :=
  symmetric_stresses_of_two_limits
    (spare_limit_mem H ha hs hm (spanningRotation .ee))
    (spare_limit_mem H ha hs hm (spanningRotation .ne)) f g h

/-- Taking the curl removes the isotropic part of the stress. -/
theorem stress_curl_mem (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (f g h : localTests (region a)) :
    realize m (velocity (per (region a) (mixed (h-f) - (pureY g - pureX g)))) ∈ A := by
  have hv := symmetric_stresses H ha hs hm f g h
  have hx : integralFunctional (region a) (stressDiv f g h).1 = 0 := by
    simp only [stressDiv,map_add,DistributionAffine2D.integral_testDerivative_eq_zero,add_zero]
  have hy : integralFunctional (region a) (stressDiv f g h).2 = 0 := by
    simp only [stressDiv,map_add,DistributionAffine2D.integral_testDerivative_eq_zero,add_zero]
  rwa [← velocity_of_curl m _ hx hy,stressDiv_curl] at hv

/-- Annihilators are quadratic on the connected disk, with scalar
Hessian. The functional `moment` uses half the squared Euclidean norm. -/
theorem quadratic_basis (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (ψ : scalars →ₗ[ℝ] ℝ)
    (hψ : ∀ ζ : scalars, AdjointScalar.mean ζ = 0 → realize m (velocity ζ) ∈ A → ψ ζ = 0) :
    ∃ α β γ k : ℝ, ψ.comp (per (region a)) = α • integralFunctional (region a) +
      β • xFunctional (region a) + γ • yFunctional (region a) + k • moment (region a) := by
  apply DistributionRigidity.quadratic (isOpen_region a) (isPreconnected_region ha)
    ⟨_,zero_mem ha⟩
  · intro φ
    have hv := stress_curl_mem H ha hs hm 0 0 φ
    simp only [sub_zero,pureY,pureX,map_zero] at hv
    apply hψ _ _ hv
    rw [per_mean]
    exact DistributionAffine2D.integral_testDerivative_eq_zero _ _
  · intro φ
    have hv := stress_curl_mem H ha hs hm 0 φ 0
    simp only [mixed,sub_zero,map_zero,zero_sub,map_neg] at hv
    apply hψ _ _ (A.neg_mem_iff.mp hv)
    rw [per_mean,map_sub]
    simp only [pureX,pureY,DistributionAffine2D.integral_testDerivative_eq_zero,sub_self]

/-- Every local scalar test with the four required zero moments is
available as a vorticity. -/
theorem four_moments (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (φ : localTests (region a)) (hφ : LocalMoments.Balanced φ)
    (hr : moment (region a) φ = 0) :
    AdjointScalar.mean (per (region a) φ) = 0 ∧ realize m (velocity (per (region a) φ)) ∈ A := by
  apply (SmoothScalarTopology.mem_iff_continuous H.closed _).mpr
  intro D _ hD
  obtain ⟨α,β,γ,k,he⟩ := quadratic_basis H ha hs hm D hD
  change D.comp (per (region a)) φ = 0
  rw [he]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hφ.1,hφ.2.1,hφ.2.2,hr,smul_zero,add_zero]

/-- Vector form, with zero angular moment and mean. -/
theorem torque_free_vectors (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (v : VectorTests (region a)) (hv : (∫ x, vectorField v x) = 0)
    (ht : LocalForcing.angularMoment v = 0) :
    SobolevLocalForcing.forcing m (region a) v ∈ A := by
  obtain ⟨hx,hy⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  rw [← velocity_of_curl m v hx hy]
  exact (four_moments H ha hs hm _ (balanced_curl v hx hy) (by rw [moment_curl,ht,neg_zero])).2

/-- One available balanced test detects a nonzero angular moment. -/
def MomentWitness (A : Submodule ℝ (Sobolev (m:ℝ))) (a : ℝ) : Prop :=
  ∃ χ : localTests (region a), LocalMoments.Balanced χ ∧ moment (region a) χ ≠ 0 ∧
    realize m (velocity (per (region a) χ)) ∈ A

/-- A nonzero moment forces the quadratic coefficient to vanish. -/
theorem three_moments (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (hw : MomentWitness A a)
    (φ : localTests (region a)) (hφ : LocalMoments.Balanced φ) :
    AdjointScalar.mean (per (region a) φ) = 0 ∧ realize m (velocity (per (region a) φ)) ∈ A := by
  obtain ⟨χ,hχ,hr,hv⟩ := hw
  apply (SmoothScalarTopology.mem_iff_continuous H.closed _).mpr
  intro D _ hD
  obtain ⟨α,β,γ,k,he⟩ := quadratic_basis H ha hs hm D hD
  have h : D.comp (per (region a)) χ = 0 := hD _ ((per_mean _ χ).trans hχ.1) hv
  rw [he] at h
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hχ.1,hχ.2.1,hχ.2.2,mul_zero,add_zero,
    zero_add,smul_eq_mul] at h
  have hk := (mul_eq_zero.mp h).resolve_right hr
  change D.comp (per (region a)) φ = 0
  rw [he,hk]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,hφ.1,hφ.2.1,hφ.2.2,
    smul_zero,zero_smul,add_zero]

/-- The lens calculation, followed by elimination of the local rotation,
yields the projection of every local vector field of zero integral. -/
theorem local_vectors (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (hm : LensPairs A ha) (hw : MomentWitness A a)
    (v : VectorTests (region a)) (hv : (∫ x, vectorField v x) = 0) :
    SobolevLocalForcing.forcing m (region a) v ∈ A := by
  obtain ⟨hx,hy⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  rw [← velocity_of_curl m v hx hy]
  exact (three_moments H ha hs hm hw _ (balanced_curl v hx hy)).2

end ControlFoundations.ScalarForcing
