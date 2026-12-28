module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.NormalizedLocalizedBump
public import FlowAnalysis.PhysicalMeanDerivative
public import FlowAnalysis.SobolevMultiplication

@[expose] public section

/-!
# The actual smooth localized mean correction

The only fixed data are the normalized localized bump and a smooth periodic
divergence-free transporting field. Both corrected fields are actual physical
functions. Their means, endpoint values, localization, periodicity and full
transport equation are proved from those functions and actual derivatives.
-/

noncomputable section

namespace FlowAnalysis.LocalizedMeanCorrection

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier TorusSobolev
open PhysicalStress CoreTransportSobolev GlobalBackgroundEvolution PhysicalMean
open PhysicalMeanDerivative SobolevMultiplication

abbrev Plane := ℝ × ℝ

structure Data (ω : Set Torus) where
  bump : NormalizedLocalizedBump.Data ω
  velocity : ℝ → Plane → Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry velocity)
  periodic : ∀ t p k, velocity t (p + shift 1 k) = velocity t p
  solenoidal : ∀ t p, divergence (velocity t) p = 0

variable {ω : Set Torus}

def bump (d : Data ω) : Plane → ℝ := NormalizedLocalizedBump.lift d.bump

theorem bump_smooth (d : Data ω) : ContDiff ℝ (⊤ : ℕ∞) (bump d) := d.bump.smooth

theorem bump_periodic (d : Data ω) (p : Plane) (k : Lattice) :
    bump d (p + shift 1 k) = bump d p := NormalizedLocalizedBump.lift_periodic d.bump p k

def jacobian (d : Data ω) (t : ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  (fderiv ℝ (Function.uncurry d.velocity) (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem jacobian_eq_fderiv (d : Data ω) (t : ℝ) (p : Plane) :
    jacobian d t p = fderiv ℝ (d.velocity t) p := by
  have h := (d.smooth.differentiable (by simp) (t, p)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  exact h.fderiv.symm

theorem jacobian_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (jacobian d)) :=
  (d.smooth.fderiv_right (by simp)).clm_comp contDiff_const

theorem jacobian_periodic (d : Data ω) (t : ℝ) (p : Plane) (k : Lattice) :
    jacobian d t (p + shift 1 k) = jacobian d t p := by
  rw [jacobian_eq_fderiv, jacobian_eq_fderiv, ← fderiv_comp_add_right]
  congr 1
  exact funext (fun x => d.periodic t x k)

theorem bump_fderiv_periodic (d : Data ω) (p : Plane) (k : Lattice) :
    fderiv ℝ (bump d) (p + shift 1 k) = fderiv ℝ (bump d) p := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext (fun x => bump_periodic d x k)

def bumpMatrix (d : Data ω) (_t : ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  bump d p • ContinuousLinearMap.id ℝ Plane

theorem bumpMatrix_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (bumpMatrix d)) :=
  ((bump_smooth d).comp contDiff_snd).smul contDiff_const

theorem bumpMatrix_periodic (d : Data ω) (t : ℝ) (p : Plane) (k : Lattice) :
    bumpMatrix d t (p + shift 1 k) = bumpMatrix d t p := by
  simp only [bumpMatrix, bump_periodic]

def correctionMatrix (d : Data ω) (t : ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  (fderiv ℝ (bump d) p (d.velocity t p)) • ContinuousLinearMap.id ℝ Plane +
    bump d p • jacobian d t p

theorem correctionMatrix_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (correctionMatrix d)) :=
  ((((bump_smooth d).fderiv_right (by simp)).comp contDiff_snd).clm_apply
    d.smooth).smul contDiff_const |>.add
      (((bump_smooth d).comp contDiff_snd).smul (jacobian_smooth d))

theorem correctionMatrix_periodic (d : Data ω) (t : ℝ) (p : Plane) (k : Lattice) :
    correctionMatrix d t (p + shift 1 k) = correctionMatrix d t p := by
  simp only [correctionMatrix, bump_fderiv_periodic, d.periodic, bump_periodic,
    jacobian_periodic]

def field (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane) (t : ℝ) (p : Plane) : Plane :=
  Y t p + bumpMatrix d t p (defect Y m t)

def control (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane) (t : ℝ) (p : Plane) : Plane :=
  H t p + bumpMatrix d t p (deriv (defect Y m) t) + correctionMatrix d t p (defect Y m t)

theorem field_eq_characteristic (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane) :
    field d Y m = CharacteristicMean.correctedField Y (bump d) (defect Y m) := by
  funext t p
  simp only [field, bumpMatrix, CharacteristicMean.correctedField,
    smul_apply, ContinuousLinearMap.id_apply]

theorem control_eq_characteristic (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane) :
    control d Y H m = CharacteristicMean.correctedControl H (bump d) (defect Y m)
      (deriv (defect Y m)) d.velocity (jacobian d) := by
  funext t p
  simp only [control, bumpMatrix, correctionMatrix, CharacteristicMean.correctedControl,
    smul_apply, ContinuousLinearMap.id_apply, add_apply]
  abel

theorem field_smooth (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (field d Y m)) :=
  hY.add ((bumpMatrix_smooth d).clm_apply ((defect_contDiff Y m hY).comp contDiff_fst))

theorem control_smooth (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (control d Y H m)) := by
  rw [control_eq_characteristic]
  exact SmoothCharacteristicMean.correctedControl_contDiff H (bump d) (defect Y m)
    d.velocity (jacobian d) hH (bump_smooth d) (defect_contDiff Y m hY)
    d.smooth (jacobian_smooth d)

theorem field_periodic (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (hp : ∀ t p k, Y t (p + shift 1 k) = Y t p) (t : ℝ) (p : Plane) (k : Lattice) :
    field d Y m t (p + shift 1 k) = field d Y m t p := by
  simp only [field, hp, bumpMatrix_periodic]

theorem control_periodic (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hp : ∀ t p k, H t (p + shift 1 k) = H t p) (t : ℝ) (p : Plane) (k : Lattice) :
    control d Y H m t (p + shift 1 k) = control d Y H m t p := by
  simp only [control, hp, bumpMatrix_periodic, correctionMatrix_periodic]

theorem field_mean (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ∀ t, Continuous (Y t)) (t : ℝ) : physicalMean (field d Y m t) = m := by
  rw [field_eq_characteristic]
  exact CharacteristicMean.integral_correctedField (volume.restrict (cell 1)) Y (bump d) m t
    (continuous_integrable _ (hY t))
    ((bump_smooth d).continuous.continuousOn.integrableOn_compact (isCompact_cell 1))
    (NormalizedLocalizedBump.lift_integral d.bump)

theorem field_eq_at_same_mean (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (t : ℝ) (hm : physicalMean (Y t) = m) : field d Y m t = Y t := by
  funext p
  simp only [field, defect_eq_zero Y m t hm, map_zero, add_zero]

theorem field_equation (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) (t : ℝ) (p : Plane)
    (heq : deriv (fun s => Y s p) t + transport (d.velocity t) (Y t) p +
      transport (Y t) (d.velocity t) p = H t p) :
    deriv (fun s => field d Y m s p) t +
      transport (d.velocity t) (field d Y m t) p +
      transport (field d Y m t) (d.velocity t) p = control d Y H m t p := by
  rw [field_eq_characteristic, control_eq_characteristic]
  simpa only [transport, jacobian_eq_fderiv] using
    SmoothCharacteristicMean.corrected_actual_equation Y H (bump d) (defect Y m)
      d.velocity (jacobian d) hY (bump_smooth d) (defect_contDiff Y m hY) t p
      (by simpa only [jacobian_eq_fderiv, transport] using heq)

theorem control_tsupport_subset (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane) (t : ℝ) :
    tsupport (control d Y H m t) ⊆ tsupport (H t) ∪ toTorus ⁻¹' tsupport d.bump.value := by
  rw [control_eq_characteristic]
  exact (CharacteristicMean.correctedControl_tsupport_subset H (bump d) (defect Y m)
    (deriv (defect Y m)) d.velocity (jacobian d) t).trans
      (union_subset_union Subset.rfl (NormalizedLocalizedBump.lift_tsupport_subset d.bump))

def fieldSobolev (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hp : ∀ t p k, Y t (p + shift 1 k) = Y t p) (n : ℕ) (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (field d Y m t) (slice_contDiff _ (field_smooth d Y m hY) t)
    (field_periodic d Y m hp t)

def controlSobolev (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ t p k, H t (p + shift 1 k) = H t p) (n : ℕ) (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (control d Y H m t) (slice_contDiff _ (control_smooth d Y H m hY hH) t)
    (control_periodic d Y H m hp t)

theorem fieldSobolev_eq (d : Data ω) (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hp : ∀ t p k, Y t (p + shift 1 k) = Y t p) (n : ℕ) (t : ℝ) :
    fieldSobolev d Y m hY hp n t = planarSobolev n (Y t) (slice_contDiff Y hY t) (hp t) +
      coefficientSobolev (bumpMatrix d) (bumpMatrix_smooth d) (bumpMatrix_periodic d)
        n t (defect Y m t) := by
  exact MixedLinearity.planarSobolev_add n _ _ _ _ _ _

theorem controlSobolev_eq (d : Data ω) (Y H : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ t p k, H t (p + shift 1 k) = H t p) (n : ℕ) (t : ℝ) :
    controlSobolev d Y H m hY hH hp n t =
      (planarSobolev n (H t) (slice_contDiff H hH t) (hp t) +
        coefficientSobolev (bumpMatrix d) (bumpMatrix_smooth d) (bumpMatrix_periodic d)
          n t (deriv (defect Y m) t)) +
        coefficientSobolev (correctionMatrix d) (correctionMatrix_smooth d)
          (correctionMatrix_periodic d) n t (defect Y m t) := by
  unfold controlSobolev control
  rw [MixedLinearity.planarSobolev_add, MixedLinearity.planarSobolev_add]
  rfl
  · exact (slice_contDiff H hH t).add
      (((bumpMatrix_smooth d).comp ((contDiff_const (c := t)).prodMk contDiff_id)).clm_apply
        contDiff_const)
  · intro p k
    simp only [hp, bumpMatrix_periodic]

end FlowAnalysis.LocalizedMeanCorrection
