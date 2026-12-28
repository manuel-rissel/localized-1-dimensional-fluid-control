module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CoreTransportSobolev

@[expose] public section

/-!
# Algebraic identities for the actual projected mixed convection

Addition and real scaling are proved first for actual planar derivatives,
then passed through quotient descent, the genuine Sobolev realization, and
the actual Leray projection. These statements concern smooth periodic
fields. They do not assert that transport is a bounded operator on H^m,
or supply a PDE solution operator.
-/

noncomputable section

namespace FlowAnalysis.MixedLinearity

open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev

abbrev Plane := ℝ × ℝ

/-- The canonical physical-to-Sobolev realization preserves actual sums. -/
theorem planarSobolev_add (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    planarSobolev m (fun p => u p + v p) (hu.add hv)
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) =
      planarSobolev m u hu hup + planarSobolev m v hv hvp := by
  apply Subtype.ext
  change ofContinuous (vectorContinuous (ofPeriodicPlanar _ _ _)) =
    ofContinuous (vectorContinuous (ofPeriodicPlanar u hu hup)) +
      ofContinuous (vectorContinuous (ofPeriodicPlanar v hv hvp))
  rw [← LocalTorusForcing.ofContinuous_add]
  congr 1
  ext q i
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change (((u p).1 + (v p).1 : ℝ) : ℂ) = ((u p).1 : ℂ) + ((v p).1 : ℂ)
    exact Complex.ofReal_add _ _
  · change (((u p).2 + (v p).2 : ℝ) : ℂ) = ((u p).2 : ℂ) + ((v p).2 : ℂ)
    exact Complex.ofReal_add _ _

theorem physicalMixed_comm (U w : Plane → Plane) :
    physicalMixed U w = physicalMixed w U := by
  funext p
  exact add_comm _ _

/-- Symmetry is inherited from the two actual physical transport terms. -/
theorem projectedMixed_comm (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) :
    projectedMixed m U w hU hw hUp hwp = projectedMixed m w U hw hU hwp hUp := by
  unfold projectedMixed
  apply congrArg (projection (m : ℝ))
  exact planarSobolev_congr m _ _ _ _ _ _ (physicalMixed_comm U w)

/-- Real scaling of the background follows from actual right scaling
and the proved symmetry; no alternative mixed operator is introduced. -/
theorem projectedMixed_smul_left (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (c : ℝ) :
    projectedMixed m (fun p => c • U p) w (hU.const_smul c) hw
      (fun p n => congrArg (fun v : Plane => c • v) (hUp p n)) hwp =
      c • projectedMixed m U w hU hw hUp hwp := by
  calc
    _ = projectedMixed m w (fun p => c • U p) hw (hU.const_smul c)
        hwp (fun p n => congrArg (fun v : Plane => c • v) (hUp p n)) :=
      projectedMixed_comm m _ _ _ _ _ _
    _ = c • projectedMixed m w U hw hU hwp hUp :=
      projectedMixed_smul_right m w U hw hU hwp hUp c
    _ = c • projectedMixed m U w hU hw hUp hwp :=
      congrArg (fun v : Sobolev (m : ℝ) => c • v)
        (projectedMixed_comm m w U hw hU hwp hUp)

/-- Differentiate the actual sum in the transported slot and use
linearity of the actual Fréchet derivative in its direction argument. -/
theorem physicalMixed_add_right {U u v : Plane → Plane}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    physicalMixed U (fun q => u q + v q) p =
      physicalMixed U u p + physicalMixed U v p := by
  unfold physicalMixed transport
  change (fderiv ℝ (u + v) p) (U p) + (fderiv ℝ U p) (u p + v p) = _
  rw [fderiv_add (hu p) (hv p), add_apply, map_add]
  abel

/-- Actual mixed convection is additive after descent, Sobolev
realization, and projection. The regularity assumptions are on the
underlying smooth periodic physical fields. -/
theorem projectedMixed_add_right (m : ℕ) (U u v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    projectedMixed m U (fun p => u p + v p) hU (hu.add hv) hUp
      (fun p n => congrArg₂ (· + ·) (hup p n) (hvp p n)) =
      projectedMixed m U u hU hu hUp hup + projectedMixed m U v hU hv hUp hvp := by
  unfold projectedMixed
  rw [planarSobolev_congr m _ _ _
    ((physicalMixed_contDiff hU hu).add (physicalMixed_contDiff hU hv)) _
    (fun p n => congrArg₂ (· + ·) (physicalMixed_periodic hUp hup p n)
      (physicalMixed_periodic hUp hvp p n))
    (funext (physicalMixed_add_right (hu.differentiable (by simp))
      (hv.differentiable (by simp))))]
  rw [planarSobolev_add]
  exact (projection (m : ℝ)).map_add _ _

end FlowAnalysis.MixedLinearity
