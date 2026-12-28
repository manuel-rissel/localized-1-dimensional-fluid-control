module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicCoreField
public import FlowAnalysis.SobolevTimeTranslation

@[expose] public section

/-!
# The complete constant-core transport equation in the actual Sobolev space

The mixed operator below is constructed from both genuine physical
transport terms, descended to the quotient, embedded in H^m, and acted on
by the actual Leray projector. It is not defined by the directional
derivative that it is subsequently proved to equal. The moving seed has
an actual H^m time derivative by SobolevTimeTranslation.
-/

noncomputable section

namespace FlowAnalysis.CoreTransportSobolev

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens SobolevTranslation SobolevTimeTranslation TorusSolenoidal
open PhysicalStress Periodization TranslatedInteractions PeriodicCoreField
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem transport_contDiff {U w : Plane → Plane}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (transport U w) :=
  (hw.fderiv_right (by simp)).clm_apply hU

theorem transport_periodic {U w : Plane → Plane}
    (hU : ∀ p n, U (p + shift 1 n) = U p)
    (hw : ∀ p n, w (p + shift 1 n) = w p) (p : Plane) (n : Lattice) :
    transport U w (p + shift 1 n) = transport U w p := by
  unfold transport
  rw [hU, ← fderiv_comp_add_right]
  congr 2
  exact funext (fun q => hw q n)

/-- Both actual physical terms of the symmetrized convection. -/
def physicalMixed (U w : Plane → Plane) (p : Plane) : Plane :=
  transport U w p + transport w U p

theorem physicalMixed_contDiff {U w : Plane → Plane}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalMixed U w) :=
  (transport_contDiff hU hw).add (transport_contDiff hw hU)

theorem physicalMixed_periodic {U w : Plane → Plane}
    (hU : ∀ p n, U (p + shift 1 n) = U p)
    (hw : ∀ p n, w (p + shift 1 n) = w p) (p : Plane) (n : Lattice) :
    physicalMixed U w (p + shift 1 n) = physicalMixed U w p := by
  rw [physicalMixed, transport_periodic hU hw, transport_periodic hw hU]
  rfl

theorem ofPeriodicPlanar_congr (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (heq : u = v) :
    ofPeriodicPlanar u hu hup = ofPeriodicPlanar v hv hvp := by
  subst v
  rfl

/-- The canonical Sobolev realization of an actual smooth real periodic field. -/
def planarSobolev (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) : Sobolev (m : ℝ) :=
  ofSmoothVector m (ofPeriodicPlanar u hu hp)

theorem planarSobolev_congr (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (heq : u = v) :
    planarSobolev m u hu hup = planarSobolev m v hv hvp := by
  subst v
  rfl

theorem planarSobolev_smul (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (c : ℝ) :
    planarSobolev m (fun p => c • u p) (hu.const_smul c)
      (fun p n => congrArg (fun v : Plane => c • v) (hp p n)) =
      c • planarSobolev m u hu hp := by
  apply Subtype.ext
  change ofContinuous (vectorContinuous (ofPeriodicPlanar _ _ _)) =
    c • ofContinuous (vectorContinuous (ofPeriodicPlanar u hu hp))
  rw [← LocalTorusForcing.ofContinuous_real_smul]
  congr 1
  ext q i
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change ((c * (u p).1 : ℝ) : ℂ) = c • ((u p).1 : ℂ)
    simp [Complex.real_smul]
  · change ((c * (u p).2 : ℝ) : ℂ) = c • ((u p).2 : ℂ)
    simp [Complex.real_smul]

theorem directionalSobolev_smul_direction (m : ℕ) (u : SmoothVector) (c : ℝ) (d : Plane) :
    directionalSobolev m u (c • d) = c • directionalSobolev m u d := by
  apply Subtype.ext
  change ofContinuous (vectorContinuous (vectorDirectional u (c • d))) =
    c • ofContinuous (vectorContinuous (vectorDirectional u d))
  rw [← LocalTorusForcing.ofContinuous_real_smul]
  congr 1
  ext q i
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  change fderiv ℝ (pullback (u i).val) p (c • d) =
    c • fderiv ℝ (pullback (u i).val) p d
  exact (fderiv ℝ (pullback (u i).val) p).map_smul c d

/-- Actual full mixed convection, followed by the actual Sobolev Leray map. -/
def projectedMixed (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (planarSobolev m (physicalMixed U w)
    (physicalMixed_contDiff hU hw) (physicalMixed_periodic hUp hwp))

theorem physicalMixed_smul_right {U w : Plane → Plane}
    (hw : Differentiable ℝ w) (c : ℝ) (p : Plane) :
    physicalMixed U (fun q => c • w q) p = c • physicalMixed U w p := by
  unfold physicalMixed transport
  change (fderiv ℝ (c • w) p) (U p) + (fderiv ℝ U p) (c • w p) = _
  rw [fderiv_const_smul (hw p), smul_apply, map_smul, smul_add]

theorem projectedMixed_smul_right (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (c : ℝ) :
    projectedMixed m U (fun p => c • w p) hU (hw.const_smul c)
      hUp (fun p n => congrArg (fun v : Plane => c • v) (hwp p n)) =
      c • projectedMixed m U w hU hw hUp hwp := by
  unfold projectedMixed
  rw [planarSobolev_congr m _ _ _ ((physicalMixed_contDiff hU hw).const_smul c)
    _ (fun p n => congrArg (fun v : Plane => c • v) (physicalMixed_periodic hUp hwp p n))
    (funext (physicalMixed_smul_right (hw.differentiable (by simp)) c))]
  rw [planarSobolev_smul]
  exact ((projection (m : ℝ)).restrictScalars ℝ).map_smul c _

/-- A proved physical core identity becomes a genuine projected H^m identity.
The projection is removed using actual zero divergence, not by convention. -/
theorem projectedMixed_eq_directional (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hdiv : ∀ p, divergence w p = 0) (d : Plane)
    (hmixed : ∀ p, physicalMixed U w p = fderiv ℝ w p d) :
    projectedMixed m U w hU hw hUp hwp =
      directionalSobolev m (ofPeriodicPlanar w hw hwp) d := by
  have hs : ofPeriodicPlanar (physicalMixed U w)
      (physicalMixed_contDiff hU hw) (physicalMixed_periodic hUp hwp) =
      vectorDirectional (ofPeriodicPlanar w hw hwp) d := by
    rw [vectorDirectional_ofPeriodicPlanar]
    exact ofPeriodicPlanar_congr _ _ _ _ _ _ (funext hmixed)
  unfold projectedMixed planarSobolev
  rw [hs]
  exact projection_directionalSobolev m _
    (ofPeriodicPlanar_hasZeroDivergence w hw hwp hdiv) d

/-- The actual centered periodized seed as a smooth quotient field. -/
def centeredSmooth {R : ℝ} (hR : 0 < R) (q : Plane) : SmoothVector :=
  ofPeriodicPlanar (centeredVortex 1 R q) (centeredVortex_contDiff zero_lt_one hR q)
    (centeredVortex_shift 1 R q)

def centeredSobolev (m : ℕ) {R : ℝ} (hR : 0 < R) (q : Plane) : Sobolev (m : ℝ) :=
  ofSmoothVector m (centeredSmooth hR q)

theorem centeredSmooth_hasZeroDivergence {R : ℝ} (hR : 0 < R) (q : Plane) :
    HasZeroDivergence (centeredSmooth hR q) :=
  ofPeriodicPlanar_hasZeroDivergence _ _ _ (centeredVortex_divergence zero_lt_one hR q)

theorem translate_centeredSmooth_zero {R : ℝ} (hR : 0 < R) (q : Plane) :
    translateVector (centeredSmooth hR 0) q = centeredSmooth hR q := by
  funext i
  apply Subtype.ext
  ext x
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective x
  fin_cases i
  · change ((centeredVortex 1 R 0 (p - q)).1 : ℂ) = ((centeredVortex 1 R q p).1 : ℂ)
    simp only [centeredVortex_eq_translate, TranslatedInteractions.translate, sub_zero]
  · change ((centeredVortex 1 R 0 (p - q)).2 : ℂ) = ((centeredVortex 1 R q p).2 : ℂ)
    simp only [centeredVortex_eq_translate, TranslatedInteractions.translate, sub_zero]

theorem centeredSobolev_eq_translate (m : ℕ) {R : ℝ} (hR : 0 < R) (q : Plane) :
    centeredSobolev m hR q = translateSobolev m (centeredSmooth hR 0) q := by
  unfold translateSobolev
  rw [translate_centeredSmooth_zero]
  rfl

theorem hasDerivAt_centeredSobolev_clock (m : ℕ) {R : ℝ} (hR : 0 < R) (z : Plane)
    {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => centeredSobolev m hR (c s • z))
      (-(c' • directionalSobolev m (centeredSmooth hR (c t • z)) z)) t := by
  have h := hasDerivAt_clockTranslate_directional m (centeredSmooth hR 0) 0 z hc
  simp only [zero_add, translate_centeredSmooth_zero] at h
  simpa only [centeredSobolev_eq_translate] using h

/-- The projected full interaction with the concrete cutoff background. -/
def coreInteraction (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (κ : ℝ) (z q : Plane) : Sobolev (m : ℝ) :=
  projectedMixed m (fun p => κ • periodicCoreField a z p) (centeredVortex 1 R q)
    ((periodicCoreField_contDiff ha z).const_smul κ)
    (centeredVortex_contDiff zero_lt_one hR q)
    (fun p n => congrArg (fun v : Plane => κ • v) (periodicCoreField_periodic a z p n))
    (centeredVortex_shift 1 R q)

theorem coreInteraction_eq_directional (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R) (κ : ℝ) (z q : Plane)
    (hmargin : ‖q‖ + R < 2 * a) :
    coreInteraction m ha hR κ z q =
      κ • directionalSobolev m (centeredSmooth hR q) z := by
  unfold coreInteraction
  rw [projectedMixed_eq_directional m _ _ _ _ _ _
    (centeredVortex_divergence zero_lt_one hR q) (κ • z)
    (fun p => centeredVortex_full_transport ha hsmall hR κ z q p hmargin)]
  exact directionalSobolev_smul_direction m (centeredSmooth hR q) κ z

/-- The actual time derivative and the full Leray-projected transport
cancel in H^m along every admissible scalar displacement clock. -/
theorem centeredSobolev_transport_equation (m : ℕ) {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R) (z : Plane)
    {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t)
    (hmargin : ‖c t • z‖ + R < 2 * a) :
    deriv (fun s => centeredSobolev m hR (c s • z)) t +
      coreInteraction m ha hR c' z (c t • z) = 0 := by
  rw [(hasDerivAt_centeredSobolev_clock m hR z hc).deriv,
    coreInteraction_eq_directional m ha hsmall hR c' z (c t • z) hmargin]
  exact neg_add_cancel _

end FlowAnalysis.CoreTransportSobolev
