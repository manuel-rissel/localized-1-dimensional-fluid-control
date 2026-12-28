module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevDensity
public import FlowAnalysis.WeakSolenoidalCharacterization
public import FlowAnalysis.PhysicalPhaseSpace

@[expose] public section

/-!
# A genuine real-solenoidal retraction of the complex Sobolev ambient space

Complex conjugation acts on actual L2 representatives. Its Fourier reflection
law and the even Sobolev weight prove an isometry at every order. Averaging
with conjugation takes the actual real part; the Leray projection then gives
a continuous retraction onto actual real weakly solenoidal Sobolev fields.
This is a function-space adapter and supplies no Navier--Stokes evolution.
-/

noncomputable section

namespace FlowAnalysis.RealSolenoidalRetraction

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusReal
open RealSmoothSobolev RealSobolevReality SobolevScale
open WeakSolenoidalCharacterization
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem conjugateVector_norm (v : Coefficient) : ‖conjugateVector v‖ = ‖v‖ := by
  exact (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin 2 => Complex.conjLIE)).norm_map v

theorem sobolevWeight_neg (s : ℝ) (k : Frequency) :
    sobolevWeight s (-k) = sobolevWeight s k := by
  simp only [sobolevWeight, squaredFrequency_neg]

theorem weighted_conjugate_norm (s : ℝ) (u : TorusL2) (k : Frequency) :
    ‖(sobolevWeight s k : ℂ) • fourier (conjugate u) k‖ =
      ‖(sobolevWeight s (-k) : ℂ) • fourier u (-k)‖ := by
  rw [fourier_conjugate, weighted_coefficient_norm, weighted_coefficient_norm,
    conjugateVector_norm, sobolevWeight_neg]

theorem conjugate_hasOrder {s : ℝ} {u : TorusL2} (hu : HasOrder s u) :
    HasOrder s (conjugate u) := by
  apply memℓp_gen
  have h := (hu.summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
    (show Function.Injective (fun k : Frequency => -k) from neg_injective)
  simpa only [weighted_conjugate_norm, Function.comp_def] using h

/-- Conjugation of the actual Sobolev field, preserving the same order. -/
def conjugation (s : ℝ) (u : Sobolev s) : Sobolev s :=
  ⟨conjugate u.val, conjugate_hasOrder u.property⟩

@[simp] theorem conjugation_underlying (s : ℝ) (u : Sobolev s) :
    (conjugation s u).val = conjugate u.val := rfl

theorem conjugation_norm (s : ℝ) (u : Sobolev s) : ‖conjugation s u‖ = ‖u‖ := by
  have h : ‖conjugation s u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_weighted_sum, norm_sq_eq_weighted_sum]
    simp_rw [conjugation_underlying, weighted_conjugate_norm]
    exact (Equiv.neg Frequency).tsum_eq
      (fun k : Frequency => ‖(sobolevWeight s k : ℂ) • fourier u.val k‖ ^ 2)
  nlinarith [norm_nonneg (conjugation s u), norm_nonneg u]

theorem conjugation_sub (s : ℝ) (u v : Sobolev s) :
    conjugation s (u - v) = conjugation s u - conjugation s v := by
  apply Subtype.ext
  exact conjugate_sub u.val v.val

theorem conjugation_isometry (s : ℝ) : Isometry (conjugation s) := by
  apply isometry_iff_dist_eq.mpr
  intro u v
  rw [dist_eq_norm, ← conjugation_sub, conjugation_norm, dist_eq_norm]

theorem conjugation_continuous (s : ℝ) : Continuous (conjugation s) :=
  (conjugation_isometry s).continuous

@[simp] theorem conjugation_involutive (s : ℝ) (u : Sobolev s) :
    conjugation s (conjugation s u) = u := by
  apply Subtype.ext
  exact conjugate_involutive u.val

theorem conjugate_add (u v : TorusL2) : conjugate (u + v) = conjugate u + conjugate v := by
  apply fourier.injective
  ext k i
  simp only [fourier_conjugate_component, map_add, lp.coeFn_add, Pi.add_apply, PiLp.add_apply]

theorem conjugate_real_smul (c : ℝ) (u : TorusL2) :
    conjugate (c • u) = c • conjugate u := by
  apply fourier.injective
  ext k i
  have hmap (v : TorusL2) : fourier (c • v) = c • fourier v :=
    (fourier.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul c v
  simp only [fourier_conjugate_component, hmap, lp.coeFn_smul, Pi.smul_apply,
    PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem conjugation_add (s : ℝ) (u v : Sobolev s) :
    conjugation s (u + v) = conjugation s u + conjugation s v := by
  apply Subtype.ext
  exact conjugate_add u.val v.val

theorem conjugation_smul (s c : ℝ) (u : Sobolev s) :
    conjugation s (c • u) = c • conjugation s u := by
  apply Subtype.ext
  exact conjugate_real_smul c u.val

def conjugationLinear (s : ℝ) : Sobolev s →ₗ[ℝ] Sobolev s where
  toFun := conjugation s
  map_add' := conjugation_add s
  map_smul' := conjugation_smul s

def conjugationCLM (s : ℝ) : Sobolev s →L[ℝ] Sobolev s :=
  (conjugationLinear s).mkContinuous 1 (fun u => by
    change ‖conjugation s u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using (conjugation_norm s u).le)

/-- Taking the real part is an operation on the actual measurable field. -/
def realPart (s : ℝ) : Sobolev s →L[ℝ] Sobolev s :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Sobolev s) + conjugationCLM s)

theorem realPart_apply (s : ℝ) (u : Sobolev s) :
    realPart s u = (1 / 2 : ℝ) • (u + conjugation s u) := rfl

theorem realPart_isReal (s : ℝ) (u : Sobolev s) : IsReal (realPart s u).val := by
  apply (isReal_iff_conjugate _).mpr
  change conjugate ((1 / 2 : ℝ) • (u.val + conjugate u.val)) =
    (1 / 2 : ℝ) • (u.val + conjugate u.val)
  rw [conjugate_real_smul, conjugate_add, conjugate_involutive, add_comm]

theorem realPart_eq_self (s : ℝ) (u : Sobolev s) (hu : IsReal u.val) :
    realPart s u = u := by
  have h : conjugation s u = u := Subtype.ext ((isReal_iff_conjugate _).mp hu)
  rw [realPart_apply, h, ← two_smul ℝ u, smul_smul]
  norm_num

theorem realPart_norm_le (s : ℝ) (u : Sobolev s) : ‖realPart s u‖ ≤ ‖u‖ := by
  rw [realPart_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
  calc
    (1 / 2 : ℝ) * ‖u + conjugation s u‖ ≤
        (1 / 2 : ℝ) * (‖u‖ + ‖conjugation s u‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖u‖ := by rw [conjugation_norm]; ring

/-- The real part followed by the genuine Leray projection. -/
def retraction (s : ℝ) : Sobolev s →L[ℝ] Sobolev s :=
  ((projection s).restrictScalars ℝ).comp (realPart s)

theorem retraction_isReal (s : ℝ) (u : Sobolev s) : IsReal (retraction s u).val :=
  leray_preserves_real (realPart_isReal s u)

theorem retraction_isWeaklySolenoidal (s : ℝ) (u : Sobolev s) :
    TorusWeakDivergence.IsWeaklySolenoidal (retraction s u).val :=
  TorusWeakDivergence.leray_isWeaklySolenoidal _

theorem retraction_eq_self (s : ℝ) (u : Sobolev s) (hr : IsReal u.val)
    (hd : TorusWeakDivergence.IsWeaklySolenoidal u.val) : retraction s u = u := by
  change projection s (realPart s u) = u
  rw [realPart_eq_self s u hr]
  exact (sobolev_projection_eq_self_iff s u).mpr hd

theorem retraction_norm_le (s : ℝ) (u : Sobolev s) : ‖retraction s u‖ ≤ ‖u‖ :=
  (projection_norm_le s (realPart s u)).trans (realPart_norm_le s u)

theorem retraction_realize (m : ℕ) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → (ℝ × ℝ)) p = 0) :
    retraction (m : ℝ) (realize m v) = realize m v := by
  apply retraction_eq_self
  · exact realize_isReal m v
  · exact (sobolev_projection_eq_self_iff _ _).mp (PhysicalPhaseSpace.projection_realize m v hv)

end FlowAnalysis.RealSolenoidalRetraction
