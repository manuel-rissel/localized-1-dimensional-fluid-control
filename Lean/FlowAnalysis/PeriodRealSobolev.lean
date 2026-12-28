module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodL2
public import FlowAnalysis.PeriodRealWeights
public import FlowAnalysis.RealOrderPhysicalTrajectories
public import FlowAnalysis.PeriodVolumeNormalization

@[expose] public section

/-!
# Actual rough Sobolev fields on the period-L quotient

The underlying objects are genuine period-L L2 equivalence classes.
The regularity condition and coordinate norm are transported by the proved
Lp pullback isometry. A separate physical Fourier norm uses the genuine
period-L integral coefficients and the frequency `2π k/L`; its two-sided
comparison with the coordinate norm is proved. All orders used below are
nonnegative; negative orders retain only the L2-based interpretation.
-/

noncomputable section

namespace FlowAnalysis.PeriodRealSobolev

open FourierLeray TorusFourier TorusSobolev RealOrderPhysicalTrajectories

def subspace {L : ℝ} (hL : 0 < L) (r : ℝ) : Submodule ℂ (PeriodL2.Space hL) :=
  (TorusSobolev.subspace r).comap (PeriodL2.pullback hL).toLinearMap

def Space {L : ℝ} (hL : 0 < L) (r : ℝ) : Type := subspace hL r

/-- Membership uses all actual rough fields with square-summable physical
Fourier coefficients, not only a preselected coordinate-defined subspace. -/
theorem mem_subspace_iff_physical {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (u : PeriodL2.Space hL) :
    u ∈ subspace hL r ↔
      Memℓp (fun k => (PeriodRealWeights.weight L r k : ℂ) •
        PeriodL2.coefficient hL u k) 2 := by
  change HasOrder r (PeriodL2.pullback hL u) ↔ _
  simp_rw [PeriodL2.coefficient_pullback]
  exact PeriodRealWeights.hasOrder_iff_weighted hL r hr _

instance {L : ℝ} (hL : 0 < L) (r : ℝ) : AddCommGroup (Space hL r) :=
  inferInstanceAs (AddCommGroup (subspace hL r))

instance {L : ℝ} (hL : 0 < L) (r : ℝ) : Module ℂ (Space hL r) :=
  inferInstanceAs (Module ℂ (subspace hL r))

/-- Amplitude-free Sobolev coordinates of actual period-L L2 classes. -/
def coordinate {L : ℝ} (hL : 0 < L) (r : ℝ) : Space hL r ≃ₗ[ℂ] Sobolev r where
  toFun u := ⟨PeriodL2.pullback hL u.val, u.property⟩
  invFun v := ⟨(PeriodL2.pullback hL).symm v.val, by
    change HasOrder r (PeriodL2.pullback hL ((PeriodL2.pullback hL).symm v.val))
    rw [(PeriodL2.pullback hL).apply_symm_apply]
    exact v.property⟩
  left_inv u := Subtype.ext ((PeriodL2.pullback hL).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((PeriodL2.pullback hL).apply_symm_apply v.val)
  map_add' u v := by
    apply Subtype.ext
    exact (PeriodL2.pullback hL).map_add u.val v.val
  map_smul' c u := by
    apply Subtype.ext
    exact (PeriodL2.pullback hL).map_smul c u.val

@[simp] theorem coordinate_underlying {L : ℝ} (hL : 0 < L) (r : ℝ)
    (u : Space hL r) : (coordinate hL r u).val = PeriodL2.pullback hL u.val := rfl

@[simp] theorem coordinate_symm_underlying {L : ℝ} (hL : 0 < L) (r : ℝ)
    (v : Sobolev r) : ((coordinate hL r).symm v).val =
      (PeriodL2.pullback hL).symm v.val := rfl

instance {L : ℝ} (hL : 0 < L) (r : ℝ) : NormedAddCommGroup (Space hL r) :=
  NormedAddCommGroup.induced (Space hL r) (Sobolev r)
    (coordinate hL r).toAddMonoidHom (coordinate hL r).injective

instance {L : ℝ} (hL : 0 < L) (r : ℝ) : NormedSpace ℂ (Space hL r) :=
  NormedSpace.induced ℂ (Space hL r) (Sobolev r) (coordinate hL r).toLinearMap

def coordinateIsometry {L : ℝ} (hL : 0 < L) (r : ℝ) :
    Space hL r ≃ₗᵢ[ℂ] Sobolev r where
  toLinearEquiv := coordinate hL r
  norm_map' _ := rfl

theorem norm_eq_coordinate {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r) :
    ‖u‖ = ‖coordinate hL r u‖ := rfl

theorem completeSpace_of_nonneg {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) :
    CompleteSpace (Space hL r) := by
  let := TorusSobolev.completeSpace_of_nonneg hr
  exact (coordinateIsometry hL r).isometry.isUniformInducing.completeSpace_congr
    (coordinateIsometry hL r).surjective |>.mpr inferInstance

theorem underlying_norm_le {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r)
    (u : Space hL r) : ‖u.val‖ ≤ ‖u‖ := by
  rw [← (PeriodL2.pullback hL).norm_map u.val]
  exact TorusSobolev.underlying_norm_le hr (coordinate hL r u)

def inclusion {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) :
    Space hL r →L[ℂ] PeriodL2.Space hL :=
  LinearMap.mkContinuous
    { toFun := fun u => u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by
      change ‖u.val‖ ≤ (1 : ℝ) * ‖u‖
      simpa only [one_mul] using underlying_norm_le hL hr u)

/-- Every actual period-L L2 field belongs to order zero. -/
def ofL2 {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) : Space hL 0 :=
  ⟨u, by
    change HasOrder 0 (PeriodL2.pullback hL u)
    simpa [HasOrder, sobolevWeight] using lp.memℓp (fourier (PeriodL2.pullback hL u))⟩

@[simp] theorem ofL2_underlying {L : ℝ} (hL : 0 < L) (u : PeriodL2.Space hL) :
    (ofL2 hL u).val = u := rfl

theorem norm_zero {L : ℝ} (hL : 0 < L) (u : Space hL 0) : ‖u‖ = ‖u.val‖ := by
  rw [norm_eq_coordinate, SobolevScale.norm_zero_eq_underlying, coordinate_underlying,
    (PeriodL2.pullback hL).norm_map]

/-- Actual smooth period-L fields embedded in the rough space. -/
def realize {L : ℝ} (hL : 0 < L) (r : ℝ) : PeriodGeometry.Field L →ₗ[ℝ] Space hL r :=
  ((coordinate hL r).symm.toLinearMap.restrictScalars ℝ).comp
    ((realizeReal r).comp (PeriodGeometry.pullback hL))

@[simp] theorem coordinate_realize {L : ℝ} (hL : 0 < L) (r : ℝ)
    (u : PeriodGeometry.Field L) :
    coordinate hL r (realize hL r u) = realizeReal r (PeriodGeometry.pullback hL u) :=
  (coordinate hL r).apply_symm_apply _

@[simp] theorem realize_underlying {L : ℝ} (hL : 0 < L) (r : ℝ)
    (u : PeriodGeometry.Field L) : (realize hL r u).val = PeriodL2.smooth hL u := by
  apply (PeriodL2.pullback hL).injective
  change (coordinate hL r (realize hL r u)).val = _
  rw [coordinate_realize, realizeReal_underlying, PeriodL2.pullback_smooth hL u 0]
  rfl

/-- Velocity/force amplitude scaling with time unchanged. -/
def rescale {L : ℝ} (hL : 0 < L) (r : ℝ) : Sobolev r →L[ℝ] Space hL r :=
  L • ((coordinateIsometry hL r).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

def normalize {L : ℝ} (hL : 0 < L) (r : ℝ) : Space hL r →L[ℝ] Sobolev r :=
  L⁻¹ • ((coordinateIsometry hL r).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

@[simp] theorem coordinate_rescale {L : ℝ} (hL : 0 < L) (r : ℝ) (v : Sobolev r) :
    coordinate hL r (rescale hL r v) = L • v := by
  change (coordinate hL r).restrictScalars ℝ
    (L • (coordinate hL r).symm v) = L • v
  rw [map_smul]
  congr 1
  exact (coordinate hL r).apply_symm_apply v

@[simp] theorem normalize_apply {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r) :
    normalize hL r u = L⁻¹ • coordinate hL r u := rfl

@[simp] theorem normalize_rescale {L : ℝ} (hL : 0 < L) (r : ℝ) (v : Sobolev r) :
    normalize hL r (rescale hL r v) = v := by
  rw [normalize_apply, coordinate_rescale, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

@[simp] theorem rescale_normalize {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Space hL r) :
    rescale hL r (normalize hL r u) = u := by
  apply (coordinate hL r).injective
  rw [coordinate_rescale, normalize_apply, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

theorem norm_rescale {L : ℝ} (hL : 0 < L) (r : ℝ) (v : Sobolev r) :
    ‖rescale hL r v‖ = L * ‖v‖ := by
  rw [norm_eq_coordinate, coordinate_rescale, norm_smul, Real.norm_eq_abs, abs_of_pos hL]

@[simp] theorem realize_rescale {L : ℝ} (hL : 0 < L) (r : ℝ)
    (v : RealSmoothSobolev.SmoothField) :
    realize hL r (PeriodGeometry.rescale hL v) = rescale hL r (realizeReal r v) := by
  apply (coordinate hL r).injective
  rw [coordinate_realize, PeriodGeometry.pullback_rescale, map_smul, coordinate_rescale]

/-- The normalized physical Hr norm, with actual quotient Fourier integrals. -/
def physicalNorm {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (u : Space hL r) : ℝ :=
  PeriodRealWeights.norm L r hr (coordinate hL r u)

theorem physicalNorm_sq {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (u : Space hL r) :
    physicalNorm hL r hr u ^ 2 = ∑' k,
      ‖(PeriodRealWeights.weight L r k : ℂ) • PeriodL2.coefficient hL u.val k‖ ^ 2 := by
  rw [physicalNorm, PeriodRealWeights.norm_sq_eq]
  congr 1
  funext k
  rw [coordinate_underlying, ← PeriodL2.coefficient_pullback]

theorem physicalNorm_le {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (u : Space hL r) :
    physicalNorm hL r hr u ≤ PeriodRealWeights.upper L r * ‖u‖ :=
  PeriodRealWeights.norm_le_coordinate L r hr (coordinate hL r u)

theorem le_physicalNorm {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (u : Space hL r) :
    PeriodRealWeights.lower L r * ‖u‖ ≤ physicalNorm hL r hr u :=
  PeriodRealWeights.lower_coordinate_le_norm hL r hr (coordinate hL r u)

theorem physicalNorm_two_pi (r : ℝ) (hr : 0 ≤ r)
    (u : Space (by positivity : 0 < 2 * Real.pi) r) :
    physicalNorm (by positivity : 0 < 2 * Real.pi) r hr u = ‖u‖ :=
  PeriodRealWeights.norm_two_pi r hr _

theorem physicalNorm_zero {L : ℝ} (hL : 0 < L) (u : Space hL 0) :
    physicalNorm hL 0 le_rfl u = ‖u.val‖ := by
  rw [physicalNorm, PeriodRealWeights.norm_zero, coordinate_underlying,
    (PeriodL2.pullback hL).norm_map]

/-- Agreement with the proved smooth natural-order physical norm. -/
theorem physicalNorm_smooth_nat {L : ℝ} (hL : 0 < L) (m : ℕ)
    (u : PeriodGeometry.Field L) :
    physicalNorm hL (m : ℝ) (by positivity) (realize hL (m : ℝ) u) =
      PeriodSobolevNorm.norm hL m u := by
  unfold physicalNorm PeriodRealWeights.norm PeriodSobolevNorm.norm
  congr 1
  apply lp.ext
  funext k
  change (PeriodRealWeights.weight L (m : ℝ) k : ℂ) •
      fourier (coordinate hL (m : ℝ) (realize hL (m : ℝ) u)).val k =
    (PeriodSobolevNorm.weight L m k : ℂ) • PeriodFourier.coefficient hL u k
  rw [coordinate_realize, realizeReal_nat,
    PeriodFourier.coefficient_pullback hL u m]
  rfl

/-- Ordinary-volume normalization in dimension two. -/
def volumeNorm {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (u : Space hL r) : ℝ :=
  L * physicalNorm hL r hr u

theorem volumeNorm_rescale_le {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (v : Sobolev r) :
    volumeNorm hL r hr (rescale hL r v) ≤ L ^ 2 * PeriodRealWeights.upper L r * ‖v‖ := by
  unfold volumeNorm
  have h := mul_le_mul_of_nonneg_left (physicalNorm_le hL r hr (rescale hL r v)) hL.le
  rw [norm_rescale] at h
  convert h using 1
  ring

theorem volumeNorm_two_pi_rescale (r : ℝ) (hr : 0 ≤ r) (v : Sobolev r) :
    volumeNorm (by positivity : 0 < 2 * Real.pi) r hr
      (rescale (by positivity : 0 < 2 * Real.pi) r v) = (2 * Real.pi) ^ 2 * ‖v‖ := by
  rw [volumeNorm, physicalNorm_two_pi, norm_rescale]
  ring

theorem volumeNorm_zero_sq_integral {L : ℝ} (hL : 0 < L) (u : Space hL 0) :
    volumeNorm hL 0 le_rfl u ^ 2 =
      ∑ i : Fin 2, ∫ q, ‖u.val i q‖ ^ 2 ∂PeriodVolumeNormalization.volume hL := by
  rw [volumeNorm, physicalNorm_zero, mul_pow, PeriodL2.norm_sq_component_integrals]
  simp only [PeriodVolumeNormalization.integral_volume, smul_eq_mul]
  rw [Finset.mul_sum]

end FlowAnalysis.PeriodRealSobolev
