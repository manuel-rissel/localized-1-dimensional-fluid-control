module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Cutoff
public import FlowAnalysis.Lens
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Actual overlap weights, positive normalization, and tensor mass estimates

This file uses the exact `Cutoff.seedCoefficient` to construct the overlap
weight of the two small vortices at centers `±(2R-η)/2` on the first axis.
All integrals are actual Bochner integrals against ordinary Lebesgue measure
on `ℝ × ℝ`. Compact support, integrability and positivity are proved, rather
than included as hypotheses on unnamed integrals.

The coordinate basis is fixed as `n = e₁`, `e = e₂`. No rotation covariance,
embedding into the torus, weak convergence of measures, or convolution theorem
is asserted here. Coordinate disk inequalities avoid confusing the Euclidean
disk with the product space's maximum-norm metric.
-/

open MeasureTheory Set

noncomputable section

namespace FlowAnalysis.LensKernel

abbrev Plane := ℝ × ℝ

/-- The actual product `b_- b_+` of the two translated radial coefficients. -/
def weight (R η : ℝ) (p : Plane) : ℝ :=
  Cutoff.seedCoefficient R ((p.1 + (2 * R - η) / 2) ^ 2 + p.2 ^ 2) *
    Cutoff.seedCoefficient R ((p.1 - (2 * R - η) / 2) ^ 2 + p.2 ^ 2)

theorem weight_nonneg (R η : ℝ) (p : Plane) : 0 ≤ weight R η p :=
  mul_nonneg (Cutoff.seedCoefficient_nonneg _ _) (Cutoff.seedCoefficient_nonneg _ _)

theorem weight_contDiff (R η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (weight R η) := by
  exact ((Cutoff.seedCoefficient_contDiff R).comp
    (((contDiff_fst.add contDiff_const).pow 2).add (contDiff_snd.pow 2))).mul
      ((Cutoff.seedCoefficient_contDiff R).comp
        (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)))

theorem weight_continuous (R η : ℝ) : Continuous (weight R η) :=
  (weight_contDiff R η).continuous

/-- A nonzero product requires membership in both open disks. -/
theorem weight_ne_zero_inside {R η : ℝ} {p : Plane} (hp : weight R η p ≠ 0) :
    (p.1 + (2 * R - η) / 2) ^ 2 + p.2 ^ 2 < R ^ 2 ∧
      (p.1 - (2 * R - η) / 2) ^ 2 + p.2 ^ 2 < R ^ 2 := by
  have hprod := mul_ne_zero_iff.mp hp
  constructor
  · by_contra hn
    exact hprod.1 (Cutoff.seedCoefficient_zero (le_of_not_gt hn))
  · by_contra hn
    exact hprod.2 (Cutoff.seedCoefficient_zero (le_of_not_gt hn))

theorem weight_support_subset (R η : ℝ) :
    Function.support (weight R η) ⊆ {p : Plane | Lens.InLens R η p.1 p.2} := by
  intro p hp
  have h := weight_ne_zero_inside hp
  exact ⟨h.1.le, h.2.le⟩

theorem lens_isClosed (R η : ℝ) :
    IsClosed {p : Plane | Lens.InLens R η p.1 p.2} := by
  exact (isClosed_le
    (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2))
    continuous_const).inter
    (isClosed_le
      (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
      continuous_const)

theorem weight_tsupport_subset (R η : ℝ) :
    tsupport (weight R η) ⊆ {p : Plane | Lens.InLens R η p.1 p.2} :=
  closure_minimal (weight_support_subset R η) (lens_isClosed R η)

/-- The actual weight has compact support; no compactness premise is imported. -/
theorem weight_hasCompactSupport {R : ℝ} (hR : 0 < R) (η : ℝ) :
    HasCompactSupport (weight R η) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-η / 2) (η / 2) ×ˢ Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  have hlens := weight_support_subset R η hp
  have hx := Lens.longitudinal_bound hR hlens
  have hy : |p.2| ≤ R := abs_le_of_sq_le_sq
    (by nlinarith [hlens.1, sq_nonneg (p.1 + (2 * R - η) / 2)]) hR.le
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  exact ⟨⟨by linarith, hx2⟩, abs_le.mp hy⟩

theorem weight_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (weight R η) :=
  (weight_continuous R η).integrable_of_hasCompactSupport (weight_hasCompactSupport hR η)

/-- The center lies in both strict disks, and the genuine weight is positive there. -/
theorem weight_center_pos {R η : ℝ} (hη : 0 < η) (hηR : η < R / 4) :
    0 < weight R η (0, 0) := by
  have hc := Lens.center_strictly_inside hη hηR
  have hb := Cutoff.seedCoefficient_pos hc
  simpa [weight] using mul_pos hb hb

/-- The scalar overlap integral denoted `a_η`. -/
def overlapIntegral (R η : ℝ) : ℝ := ∫ p : Plane, weight R η p

/-- Positivity uses continuity and positivity on an open neighborhood of zero. -/
theorem overlapIntegral_pos {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) : 0 < overlapIntegral R η := by
  exact integral_pos_of_integrable_nonneg_nonzero (weight_continuous R η)
    (weight_integrable hR η) (weight_nonneg R η) (weight_center_pos hη hηR).ne'

/-- The positive longitudinal gap in the overlap lens. -/
def gap (R η : ℝ) (p : Plane) : ℝ := (2 * R - η) ^ 2 / 4 - p.1 ^ 2

/-- The exact negative of the `ee` component of the unnormalized stress. -/
def massDensity (R η : ℝ) (p : Plane) : ℝ := 2 * weight R η p * gap R η p

/-- The positive normalization is defined by an actual spatial integral. -/
def mass (R η : ℝ) : ℝ := ∫ p : Plane, massDensity R η p

theorem massDensity_continuous (R η : ℝ) : Continuous (massDensity R η) :=
  (continuous_const.mul (weight_continuous R η)).mul
    (continuous_const.sub (continuous_fst.pow 2))

theorem massDensity_hasCompactSupport {R : ℝ} (hR : 0 < R) (η : ℝ) :
    HasCompactSupport (massDensity R η) :=
  ((weight_hasCompactSupport hR η).mul_left (f := fun _ => (2 : ℝ))).mul_right

theorem massDensity_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (massDensity R η) :=
  (massDensity_continuous R η).integrable_of_hasCompactSupport
    (massDensity_hasCompactSupport hR η)

/-- The lens lower bound holds after multiplication by the actual weight,
also off the lens because the weight vanishes there. -/
theorem massDensity_lower {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (p : Plane) :
    (3 / 2 : ℝ) * R ^ 2 * weight R η p ≤ massDensity R η p := by
  by_cases hw : weight R η p = 0
  · simp [massDensity, hw]
  · have hg := Lens.gap_bound hR hη hηR (weight_support_subset R η hw)
    have hm := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (weight_nonneg R η p))
    dsimp [massDensity, gap]
    nlinarith

theorem gap_upper {R η : ℝ} (_hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (p : Plane) : gap R η p ≤ R ^ 2 := by
  have hprod : 0 ≤ η * (4 * R - η) := mul_nonneg hη.le (by linarith)
  dsimp [gap]
  nlinarith [sq_nonneg p.1]

theorem massDensity_upper {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (p : Plane) :
    massDensity R η p ≤ 2 * R ^ 2 * weight R η p := by
  have hm := mul_le_mul_of_nonneg_left (gap_upper hR hη hηR p)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (weight_nonneg R η p))
  dsimp [massDensity]
  nlinarith

theorem massDensity_nonneg {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) (p : Plane) : 0 ≤ massDensity R η p := by
  apply le_trans _ (massDensity_lower hR hη hηR p)
  have hw := weight_nonneg R η p
  positivity

/-- Integration derives the lower bound; it is not an assumption. -/
theorem mass_lower {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) :
    (3 / 2 : ℝ) * R ^ 2 * overlapIntegral R η ≤ mass R η := by
  have hi := integral_mono ((weight_integrable hR η).const_mul ((3 / 2 : ℝ) * R ^ 2))
    (massDensity_integrable hR η) (massDensity_lower hR hη hηR)
  simpa only [integral_const_mul, overlapIntegral, mass] using hi

theorem mass_upper {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η ≤ R / 4) :
    mass R η ≤ 2 * R ^ 2 * overlapIntegral R η := by
  have hi := integral_mono (massDensity_integrable hR η)
    ((weight_integrable hR η).const_mul (2 * R ^ 2)) (massDensity_upper hR hη hηR)
  simpa only [integral_const_mul, overlapIntegral, mass] using hi

theorem mass_pos {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) : 0 < mass R η :=
  Lens.normalization_positive hR (overlapIntegral_pos hR hη hηR)
    (mass_lower hR hη hηR.le)

/-- The actual small vortex translated to the left center. -/
def vortexMinus (R η : ℝ) (p : Plane) : Plane :=
  Cutoff.smallW R (p.1 + (2 * R - η) / 2, p.2)

/-- The actual small vortex translated to the right center. -/
def vortexPlus (R η : ℝ) (p : Plane) : Plane :=
  Cutoff.smallW R (p.1 - (2 * R - η) / 2, p.2)

def nnDensity (R η : ℝ) (p : Plane) : ℝ := 2 * weight R η p * p.2 ^ 2
def eeDensity (R η : ℝ) (p : Plane) : ℝ := -massDensity R η p
def neDensity (R η : ℝ) (p : Plane) : ℝ := -2 * weight R η p * p.1 * p.2

/-- The `nn` formula is computed from the actual two translated vortex profiles. -/
theorem nnDensity_from_vortices (R η : ℝ) (p : Plane) :
    nnDensity R η p =
      (vortexMinus R η p).1 * (vortexPlus R η p).1 +
        (vortexPlus R η p).1 * (vortexMinus R η p).1 := by
  dsimp [nnDensity, weight, vortexMinus, vortexPlus, Cutoff.smallW]
  ring

theorem eeDensity_from_vortices (R η : ℝ) (p : Plane) :
    eeDensity R η p =
      (vortexMinus R η p).2 * (vortexPlus R η p).2 +
        (vortexPlus R η p).2 * (vortexMinus R η p).2 := by
  dsimp [eeDensity, massDensity, gap, weight, vortexMinus, vortexPlus, Cutoff.smallW]
  ring

theorem neDensity_from_vortices (R η : ℝ) (p : Plane) :
    neDensity R η p =
      (vortexMinus R η p).1 * (vortexPlus R η p).2 +
        (vortexPlus R η p).1 * (vortexMinus R η p).2 := by
  dsimp [neDensity, weight, vortexMinus, vortexPlus, Cutoff.smallW]
  ring

theorem nnDensity_continuous (R η : ℝ) : Continuous (nnDensity R η) :=
  (continuous_const.mul (weight_continuous R η)).mul (continuous_snd.pow 2)

theorem nnDensity_hasCompactSupport {R : ℝ} (hR : 0 < R) (η : ℝ) :
    HasCompactSupport (nnDensity R η) :=
  ((weight_hasCompactSupport hR η).mul_left (f := fun _ => (2 : ℝ))).mul_right

theorem nnDensity_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (nnDensity R η) :=
  (nnDensity_continuous R η).integrable_of_hasCompactSupport
    (nnDensity_hasCompactSupport hR η)

theorem nnDensity_nonneg (R η : ℝ) (p : Plane) : 0 ≤ nnDensity R η p :=
  mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg R η p)) (sq_nonneg p.2)

theorem nnDensity_upper (R η : ℝ) (p : Plane) :
    nnDensity R η p ≤ 2 * R * η * weight R η p := by
  by_cases hw : weight R η p = 0
  · simp [nnDensity, hw]
  · have hy := Lens.transverse_bound (weight_support_subset R η hw)
    have hm := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (weight_nonneg R η p))
    dsimp [nnDensity]
    nlinarith

theorem nnDensity_integral_upper {R : ℝ} (hR : 0 < R) (η : ℝ) :
    (∫ p : Plane, nnDensity R η p) ≤ 2 * R * η * overlapIntegral R η := by
  have hi := integral_mono (nnDensity_integrable hR η)
    ((weight_integrable hR η).const_mul (2 * R * η)) (nnDensity_upper R η)
  simpa only [integral_const_mul, overlapIntegral] using hi

/-- The normalized entries of the actual mixed stress. -/
def normalizedEE (R η : ℝ) (p : Plane) : ℝ := eeDensity R η p / mass R η
def normalizedNN (R η : ℝ) (p : Plane) : ℝ := nnDensity R η p / mass R η
def normalizedNE (R η : ℝ) (p : Plane) : ℝ := neDensity R η p / mass R η

theorem normalizedEE_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (normalizedEE R η) :=
  (massDensity_integrable hR η).neg.div_const _

theorem normalizedNN_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (normalizedNN R η) :=
  (nnDensity_integrable hR η).div_const _

/-- Exact signed `ee` mass of the normalized tensor. -/
theorem normalizedEE_integral {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, normalizedEE R η p) = -1 := by
  change (∫ p : Plane, -massDensity R η p / mass R η) = -1
  rw [integral_div, integral_neg]
  change -mass R η / mass R η = -1
  rw [neg_div, div_self (mass_pos hR hη hηR).ne']

/-- The `ee` total variation is exactly one, for the actual density. -/
theorem normalizedEE_integral_abs {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, |normalizedEE R η p|) = 1 := by
  have hm := mass_pos hR hη hηR
  calc
    _ = ∫ p : Plane, massDensity R η p / mass R η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change abs (-massDensity R η p / mass R η) = massDensity R η p / mass R η
        rw [abs_div, abs_neg,
          abs_of_nonneg (massDensity_nonneg hR hη hηR.le p), abs_of_pos hm])
    _ = 1 := by rw [integral_div]; exact div_self hm.ne'

/-- The actual `nn` total variation equals its signed mass. -/
theorem normalizedNN_integral_abs_eq {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, |normalizedNN R η p|) =
      (∫ p : Plane, nnDensity R η p) / mass R η := by
  have hm := mass_pos hR hη hηR
  calc
    _ = ∫ p : Plane, nnDensity R η p / mass R η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change |nnDensity R η p / mass R η| = nnDensity R η p / mass R η
        rw [abs_div, abs_of_nonneg (nnDensity_nonneg R η p), abs_of_pos hm])
    _ = _ := integral_div _ _

/-- The `nn` total-variation estimate, with all integrals constructed. -/
theorem normalizedNN_integral_abs_le {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, |normalizedNN R η p|) ≤ 4 * η / (3 * R) := by
  rw [normalizedNN_integral_abs_eq hR hη hηR]
  exact Lens.normalized_nn_bound hR hη.le (mass_pos hR hη hηR)
    (mass_lower hR hη hηR.le) (nnDensity_integral_upper hR η)

/-- The absolute signed `nn` integral obeys the same bound as total variation. -/
theorem normalizedNN_abs_integral_le {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    |∫ p : Plane, normalizedNN R η p| ≤ 4 * η / (3 * R) :=
  abs_integral_le_integral_abs.trans (normalizedNN_integral_abs_le hR hη hηR)

theorem neDensity_continuous (R η : ℝ) : Continuous (neDensity R η) :=
  (((continuous_const.mul (weight_continuous R η)).mul continuous_fst).mul continuous_snd)

theorem neDensity_hasCompactSupport {R : ℝ} (hR : 0 < R) (η : ℝ) :
    HasCompactSupport (neDensity R η) :=
  (((weight_hasCompactSupport hR η).mul_left (f := fun _ => (-2 : ℝ))).mul_right).mul_right

theorem neDensity_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (neDensity R η) :=
  (neDensity_continuous R η).integrable_of_hasCompactSupport
    (neDensity_hasCompactSupport hR η)

theorem normalizedNE_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) :
    Integrable (normalizedNE R η) :=
  (neDensity_integrable hR η).div_const _

/-- A deliberately coarse off-diagonal estimate: `|x| ≤ η/2` and `|y| ≤ R`
on the support imply `|S_ne| ≤ R η a_η(x)`. This already suffices for concentration. -/
theorem neDensity_abs_upper {R : ℝ} (hR : 0 < R) (η : ℝ) (p : Plane) :
    |neDensity R η p| ≤ R * η * weight R η p := by
  by_cases hw : weight R η p = 0
  · simp [neDensity, hw]
  · have hlens := weight_support_subset R η hw
    have hx := Lens.longitudinal_bound hR hlens
    have hy : |p.2| ≤ R := abs_le_of_sq_le_sq
      (by nlinarith [hlens.1, sq_nonneg (p.1 + (2 * R - η) / 2)]) hR.le
    have hxy := mul_le_mul hx hy (abs_nonneg p.2) ((abs_nonneg p.1).trans hx)
    calc
      |neDensity R η p| = (2 * weight R η p) * (|p.1| * |p.2|) := by
        simp only [neDensity, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (weight_nonneg R η p)]
        ring
      _ ≤ (2 * weight R η p) * ((η / 2) * R) :=
        mul_le_mul_of_nonneg_left hxy (by have := weight_nonneg R η p; positivity)
      _ = R * η * weight R η p := by ring

theorem neDensity_integral_abs_upper {R : ℝ} (hR : 0 < R) (η : ℝ) :
    (∫ p : Plane, |neDensity R η p|) ≤ R * η * overlapIntegral R η := by
  have hi := integral_mono (neDensity_integrable hR η).abs
    ((weight_integrable hR η).const_mul (R * η)) (neDensity_abs_upper hR η)
  simpa only [integral_const_mul, overlapIntegral] using hi

theorem normalizedNE_integral_abs_eq {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, |normalizedNE R η p|) =
      (∫ p : Plane, |neDensity R η p|) / mass R η := by
  calc
    _ = ∫ p : Plane, |neDensity R η p| / mass R η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change |neDensity R η p / mass R η| = |neDensity R η p| / mass R η
        rw [abs_div, abs_of_pos (mass_pos hR hη hηR)])
    _ = _ := integral_div _ _

/-- The off-diagonal total variation bound of order `η/R` suffices
for concentration at fixed positive radius. -/
theorem normalizedNE_integral_abs_le {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    (∫ p : Plane, |normalizedNE R η p|) ≤ 2 * η / (3 * R) := by
  rw [normalizedNE_integral_abs_eq hR hη hηR]
  apply (div_le_iff₀ (mass_pos hR hη hηR)).mpr
  calc
    (∫ p : Plane, |neDensity R η p|) ≤ R * η * overlapIntegral R η :=
      neDensity_integral_abs_upper hR η
    _ = (2 * η / (3 * R)) * ((3 / 2 : ℝ) * R ^ 2 * overlapIntegral R η) := by
      field_simp
    _ ≤ (2 * η / (3 * R)) * mass R η :=
      mul_le_mul_of_nonneg_left (mass_lower hR hη hηR.le) (by positivity)

theorem weight_zero_of_not_inLens {R η : ℝ} {p : Plane}
    (hp : ¬ Lens.InLens R η p.1 p.2) : weight R η p = 0 := by
  by_contra hw
  exact hp (weight_support_subset R η hw)

theorem normalizedEE_tsupport_subset (R η : ℝ) :
    tsupport (normalizedEE R η) ⊆ {p : Plane | Lens.InLens R η p.1 p.2} := by
  apply closure_minimal _ (lens_isClosed R η)
  intro p hp
  by_contra hn
  exact hp (by simp [normalizedEE, eeDensity, massDensity, weight_zero_of_not_inLens hn])

theorem normalizedNN_tsupport_subset (R η : ℝ) :
    tsupport (normalizedNN R η) ⊆ {p : Plane | Lens.InLens R η p.1 p.2} := by
  apply closure_minimal _ (lens_isClosed R η)
  intro p hp
  by_contra hn
  exact hp (by simp [normalizedNN, nnDensity, weight_zero_of_not_inLens hn])

theorem normalizedNE_tsupport_subset (R η : ℝ) :
    tsupport (normalizedNE R η) ⊆ {p : Plane | Lens.InLens R η p.1 p.2} := by
  apply closure_minimal _ (lens_isClosed R η)
  intro p hp
  by_contra hn
  exact hp (by simp [normalizedNE, neDensity, weight_zero_of_not_inLens hn])

end FlowAnalysis.LensKernel
