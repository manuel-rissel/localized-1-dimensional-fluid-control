module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevScale
public import FlowAnalysis.SobolevProductEstimates
public import FlowAnalysis.ShiftedPhysicalScaling

@[expose] public section

/-!
# Actual lower-order residual bounds for the two pulse scalings

Every operator estimate is instantiated with the genuine physical negative
Laplacian and projected convection. The only spatial bound supplied for a
remainder is its higher Sobolev norm. In particular these statements have
no operator-bound premise and no bounded same-order convection assumption.

The shifted endpoint theorem uses an actual free equation and actual time
derivatives. Its uniform high-order bound remains an explicit input, rather
than an asserted consequence of solution existence.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPulseBounds

open Set
open TorusSobolev Periodization CoreTransportSobolev PhysicalQuadratic
open ViscousProfiles SobolevScale SobolevProductEstimates ShiftedPhysicalScaling

abbrev Plane := ℝ × ℝ

def viscousConstant : ℝ := 4 * Real.pi ^ 2

theorem viscousConstant_nonneg : 0 ≤ viscousConstant := by
  unfold viscousConstant
  positivity

def residualConstant (m : ℕ) (ν M : ℝ) : ℝ :=
  ν * viscousConstant * M + transportConstant m * M ^ 2

theorem residualConstant_nonneg (m : ℕ) {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) :
    0 ≤ residualConstant m ν M := by
  unfold residualConstant
  exact add_nonneg (mul_nonneg (mul_nonneg hν viscousConstant_nonneg) hM)
    (mul_nonneg (transportConstant_nonneg m) (sq_nonneg M))

def smallResidual (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hp : ∀ p n, w (p + shift 1 n) = w p) (δ ν : ℝ) : Sobolev (m : ℝ) :=
  δ • (ν • viscousSobolev m w hw hp + selfConvection m w hw hp)

/-- The actual lower-order residual is O(delta) on a bounded H^(m+2) set. -/
theorem norm_smallResidual_le (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hp : ∀ p n, w (p + shift 1 n) = w p) {δ ν M : ℝ}
    (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (hbound : ‖planarSobolev (m + 2) w hw hp‖ ≤ M) :
    ‖smallResidual m w hw hp δ ν‖ ≤ δ * residualConstant m ν M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hbound
  have hA : ‖viscousSobolev m w hw hp‖ ≤ viscousConstant * M :=
    (norm_viscousSobolev_le m w hw hp).trans
      (mul_le_mul_of_nonneg_left hbound viscousConstant_nonneg)
  have hB : ‖selfConvection m w hw hp‖ ≤ transportConstant m * M ^ 2 :=
    (norm_selfConvection_le m w hw hp).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hM).mpr hbound) (transportConstant_nonneg m))
  unfold smallResidual
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  apply mul_le_mul_of_nonneg_left _ hδ
  calc
    _ ≤ ‖ν • viscousSobolev m w hw hp‖ + ‖selfConvection m w hw hp‖ := norm_add_le _ _
    _ = ν * ‖viscousSobolev m w hw hp‖ + ‖selfConvection m w hw hp‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
    _ ≤ ν * (viscousConstant * M) + transportConstant m * M ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hA hν) hB
    _ = residualConstant m ν M := by unfold residualConstant; ring

def shiftedConstant (m : ℕ) (ν Z M : ℝ) : ℝ :=
  (2 * transportConstant m) * Z * M + residualConstant m ν M + ν * viscousConstant * Z

theorem shiftedConstant_nonneg (m : ℕ) {ν Z M : ℝ}
    (hν : 0 ≤ ν) (hZ : 0 ≤ Z) (hM : 0 ≤ M) : 0 ≤ shiftedConstant m ν Z M := by
  unfold shiftedConstant
  have hC := transportConstant_nonneg m
  have hR := residualConstant_nonneg m hν hM
  have hA := viscousConstant_nonneg
  positivity

/-- Exact operator estimates give the O(sigma) shifted residual for
sigma in [0,1]. The fixed shift enters only through its actual H^(m+2) norm. -/
theorem norm_shiftedResidual_le (m : ℕ) (ζ w : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) {σ ν M : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (hbound : ‖planarSobolev (m + 2) w hw hwp‖ ≤ M) :
    ‖shiftedResidual m ζ w hζ hw hζp hwp σ ν‖ ≤
      σ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M := by
  let Z : ℝ := ‖planarSobolev (m + 2) ζ hζ hζp‖
  have hZ : 0 ≤ Z := norm_nonneg _
  have hM : 0 ≤ M := (norm_nonneg _).trans hbound
  have hC := transportConstant_nonneg m
  have hQ : ‖σ • projectedMixed m ζ w hζ hw hζp hwp‖ ≤
      σ * ((2 * transportConstant m) * Z * M) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    apply mul_le_mul_of_nonneg_left _ hσ.1
    exact (norm_projectedMixed_le m ζ w hζ hw hζp hwp).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hδσ : σ ^ 2 ≤ σ := by nlinarith [mul_nonneg hσ.1 (sub_nonneg.mpr hσ.2)]
  have hsmall : ‖smallResidual m w hw hwp (σ ^ 2) ν‖ ≤ σ * residualConstant m ν M :=
    (norm_smallResidual_le m w hw hwp (sq_nonneg σ) hν hbound).trans
      (mul_le_mul_of_nonneg_right hδσ (residualConstant_nonneg m hν hM))
  have hfixed : ‖σ • (ν • viscousSobolev m ζ hζ hζp)‖ ≤
      σ * (ν * viscousConstant * Z) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hσ.1, abs_of_nonneg hν]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_viscousSobolev_le m ζ hζ hζp) hν) hσ.1
    convert h using 1
    unfold viscousConstant Z
    ring
  calc
    _ ≤ ‖σ • projectedMixed m ζ w hζ hw hζp hwp‖ +
        ‖smallResidual m w hw hwp (σ ^ 2) ν‖ +
        ‖σ • (ν • viscousSobolev m ζ hζ hζp)‖ := norm_add₃_le
    _ ≤ σ * ((2 * transportConstant m) * Z * M) + σ * residualConstant m ν M +
        σ * (ν * viscousConstant * Z) := add_le_add (add_le_add hQ hsmall) hfixed
    _ = _ := by unfold shiftedConstant Z; ring

theorem norm_shiftedResidual_le_sqrt (m : ℕ) (ζ w : Plane → Plane)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) {δ ν M : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (hbound : ‖planarSobolev (m + 2) w hw hwp‖ ≤ M) :
    ‖shiftedResidual m ζ w hζ hw hζp hwp (Real.sqrt δ) ν‖ ≤
      Real.sqrt δ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M :=
  norm_shiftedResidual_le m ζ w hζ hw hζp hwp
    ⟨Real.sqrt_nonneg δ, (Real.sqrt_le_one).mpr hδ.2⟩ hν hbound

/-- Actual physical endpoint estimate with all spatial operator estimates
discharged. Only the actual free solution equation, temporal regularity,
and a uniform higher norm of its remainder are supplied. -/
theorem physical_endpoint_error_le_sqrt (m : ℕ) (ζ : Plane → Plane)
    (w : ℝ → Plane → Plane) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hζp : ∀ p n, ζ (p + shift 1 n) = ζ p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : ℝ → Sobolev (m : ℝ)) {δ ν M : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 ≤ ν)
    (hwd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) (wdot r) r)
    (hfree : ∀ r ∈ Icc (0 : ℝ) 1,
      PhysicalScaling.navierStokesResidual m (shiftedField ζ w (Real.sqrt δ) (δ * r))
        (shiftedField_contDiff hζ hw (Real.sqrt δ) (δ * r))
        (shiftedField_periodic hζp hwp (Real.sqrt δ) (δ * r))
        (deriv (shiftedSobolev m ζ w hζ hw hζp hwp (Real.sqrt δ)) (δ * r)) 0 ν = 0)
    (hhigh : ∀ r ∈ Ico (0 : ℝ) 1, ‖planarSobolev (m + 2) (w r) (hw r) (hwp r)‖ ≤ M) :
    ‖planarSobolev m (w 1) (hw 1) (hwp 1) -
      (planarSobolev m (w 0) (hw 0) (hwp 0) - selfConvection m ζ hζ hζp)‖ ≤
      Real.sqrt δ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M := by
  apply physical_endpoint_error_le m ζ w hζ hw hζp hwp wdot (Real.sqrt δ) ν
    (Real.sqrt δ * shiftedConstant m ν (‖planarSobolev (m + 2) ζ hζ hζp‖) M)
    (Real.sqrt_ne_zero'.mpr hδ) hwd
  · simpa only [Real.sq_sqrt hδ.le] using hfree
  · intro r hr
    exact norm_shiftedResidual_le_sqrt m ζ (w r) hζ (hw r) hζp (hwp r)
      ⟨hδ.le, hδ₁⟩ hν (hhigh r hr)

end FlowAnalysis.PhysicalPulseBounds
