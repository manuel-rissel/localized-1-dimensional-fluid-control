module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodRoughTrajectories
public import FlowAnalysis.RoughPhysicalPressure

@[expose] public section

/-!
# Actual pressure for rough controlled trajectories on the period-L torus

Normalize the physical velocity and force by u(x)=L*v(x/L).  Their actual
real pressure is p_L(x)=L^2*p_1(x/L).  Its planar derivative, periodicity,
Poisson equation and zero mean for both Haar and ordinary volume are proved.
The pressure gradient realizes the unprojected physical right-hand side,
without changing the original localized physical force.

Every period-L controlled witness consequently satisfies the actual
velocity-pressure equation off its finite switching set and almost
everywhere in time.  The order-zero lowering additionally differentiates
the actual L2 state itself.  No time-distribution, energy-class or standard
unique-solution identification is asserted by these results.
-/

noncomputable section

namespace FlowAnalysis.PeriodRoughPressure

open Set Filter MeasureTheory PeriodGeometry PeriodRealSobolev
open RealOrderPhysicalTrajectories
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual physical pressure, with the amplitude required when time
is unchanged by spatial-period normalization. -/
def pressure {L : ℝ} (hL : 0 < L) (u f : Field L) : Plane → ℝ :=
  fun p => L ^ 2 * PhysicalPressureRecovery.pressure
    ((PeriodGeometry.rescale hL).symm u) ((PeriodGeometry.rescale hL).symm f) (L⁻¹ • p)

theorem pressure_contDiff {L : ℝ} (hL : 0 < L) (u f : Field L) :
    ContDiff ℝ (⊤ : ℕ∞) (pressure hL u f) :=
  contDiff_const.mul
    ((PhysicalPressureRecovery.pressure_contDiff _ _).comp (contDiff_const.fun_smul contDiff_id))

theorem pressure_periodic {L : ℝ} (hL : 0 < L) (u f : Field L)
    (p : Plane) (n : Periodization.Lattice) :
    pressure hL u f (p + Periodization.shift L n) = pressure hL u f p := by
  simp only [pressure, smul_add, inv_smul_shift hL, PhysicalPressureRecovery.pressure_periodic]

theorem pressure_rescale {L : ℝ} (hL : 0 < L)
    (u f : RealSmoothSobolev.SmoothField) (p : Plane) :
    pressure hL (PeriodGeometry.rescale hL u) (PeriodGeometry.rescale hL f) p =
      L ^ 2 * PhysicalPressureRecovery.pressure u f (L⁻¹ • p) := by
  simp only [pressure, (PeriodGeometry.rescale hL).symm_apply_apply]

theorem pressure_fderiv {L : ℝ} (hL : 0 < L) (u f : Field L) (p d : Plane) :
    fderiv ℝ (pressure hL u f) p d =
      L * fderiv ℝ (PhysicalPressureRecovery.pressure
        ((PeriodGeometry.rescale hL).symm u) ((PeriodGeometry.rescale hL).symm f))
          (L⁻¹ • p) d :=
  PeriodDifferential.pressure_derivative_scale hL
    ((PhysicalPressureRecovery.pressure_contDiff _ _).differentiable (by simp)) p d

/-- A genuine smooth periodic physical field representing the pressure gradient. -/
def pressureGradient {L : ℝ} (hL : 0 < L) (u f : Field L) : Field L :=
  PeriodGeometry.rescale hL (PhysicalPressureRecovery.pressureGradient
    ((PeriodGeometry.rescale hL).symm u) ((PeriodGeometry.rescale hL).symm f))

theorem pressureGradient_apply {L : ℝ} (hL : 0 < L) (u f : Field L) (p : Plane) :
    (pressureGradient hL u f : Plane → Plane) p =
      PeriodicStationarity.planarGradient (pressure hL u f) p := by
  rw [pressureGradient, PeriodGeometry.rescale_apply, PhysicalPressureRecovery.pressureGradient_apply]
  apply Prod.ext
  · exact (pressure_fderiv hL u f p (1, 0)).symm
  · exact (pressure_fderiv hL u f p (0, 1)).symm

@[simp] theorem pressureGradient_rescale {L : ℝ} (hL : 0 < L)
    (u f : RealSmoothSobolev.SmoothField) :
    pressureGradient hL (PeriodGeometry.rescale hL u) (PeriodGeometry.rescale hL f) =
      PeriodGeometry.rescale hL (PhysicalPressureRecovery.pressureGradient u f) := by
  simp only [pressureGradient, (PeriodGeometry.rescale hL).symm_apply_apply]

theorem transport_sub_rescale {L : ℝ} (hL : 0 < L)
    (u f : RealSmoothSobolev.SmoothField) :
    PeriodControl.transportField (PeriodGeometry.rescale hL u) (PeriodGeometry.rescale hL u) -
        PeriodGeometry.rescale hL f =
      PeriodGeometry.rescale hL (PhysicalTranslatedControl.transportField u u - f) := by
  apply Subtype.ext
  funext p
  change PhysicalStress.transport (PeriodGeometry.rescale hL u : Plane → Plane)
      (PeriodGeometry.rescale hL u : Plane → Plane) p -
        L • (f : Plane → Plane) (L⁻¹ • p) =
      L • (PhysicalStress.transport (u : Plane → Plane) (u : Plane → Plane) (L⁻¹ • p) -
        (f : Plane → Plane) (L⁻¹ • p))
  rw [PeriodDifferential.transport_rescale, smul_sub]

/-- The normalized pressure solves the actual physical Poisson equation. -/
theorem pressure_poisson {L : ℝ} (hL : 0 < L) (u f : Field L) (p : Plane) :
    ViscousProfiles.scalarNegativeLaplacian (pressure hL u f) p =
      PhysicalStress.divergence
        ((PeriodControl.transportField u u - f : Field L) : Plane → Plane) p := by
  obtain ⟨v, rfl⟩ := (PeriodGeometry.rescale hL).surjective u
  obtain ⟨g, rfl⟩ := (PeriodGeometry.rescale hL).surjective f
  have hp : pressure hL (PeriodGeometry.rescale hL v) (PeriodGeometry.rescale hL g) =
      fun q => L ^ 2 * PhysicalPressureRecovery.pressure v g (L⁻¹ • q) := by
    funext q
    exact pressure_rescale hL v g q
  rw [hp, transport_sub_rescale, PeriodDifferential.divergence_rescale,
    PeriodDifferential.scalarNegativeLaplacian_scale
      (PhysicalPressureRecovery.pressure_contDiff v g)]
  have hc : L ^ 2 * (L⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hL.ne', one_pow]
  rw [hc, one_mul, PhysicalPressureRecovery.pressure_poisson]

/-- The actual real unit-torus quotient representative of the canonical pressure. -/
def unitPressureQuotient (u f : RealSmoothSobolev.SmoothField) : C(TorusFourier.Torus, ℝ) :=
  ⟨fun q => ((TorusSmooth.ofRealPeriodic (PhysicalPressureRecovery.pressure u f)
    (PhysicalPressureRecovery.pressure_contDiff u f)
    (PhysicalPressureRecovery.pressure_periodic u f)).val q).re,
    Complex.continuous_re.comp
      (TorusSmooth.ofRealPeriodic (PhysicalPressureRecovery.pressure u f)
        (PhysicalPressureRecovery.pressure_contDiff u f)
        (PhysicalPressureRecovery.pressure_periodic u f)).val.continuous⟩

@[simp] theorem unitPressureQuotient_toTorus (u f : RealSmoothSobolev.SmoothField)
    (p : Plane) :
    unitPressureQuotient u f (LocalTorusForcing.toTorus p) =
      PhysicalPressureRecovery.pressure u f p := rfl

theorem unitPressureQuotient_mean_zero (u f : RealSmoothSobolev.SmoothField) :
    (∫ q : TorusFourier.Torus, unitPressureQuotient u f q) = 0 :=
  PhysicalPressureRecovery.pressure_realMean_zero u f

/-- The real continuous pressure on the genuine period-L quotient. -/
def pressureQuotient {L : ℝ} (hL : 0 < L) (u f : Field L) : C(PeriodGeometry.Torus L, ℝ) :=
  (L ^ 2 : ℝ) • ((unitPressureQuotient
    ((PeriodGeometry.rescale hL).symm u) ((PeriodGeometry.rescale hL).symm f)).comp
      ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩)

@[simp] theorem pressureQuotient_toTorus {L : ℝ} (hL : 0 < L)
    (u f : Field L) (p : Plane) :
    pressureQuotient hL u f (PeriodGeometry.toTorus L p) = pressure hL u f p := by
  change L ^ 2 * unitPressureQuotient _ _
    ((torusScale hL).symm (PeriodGeometry.toTorus L p)) = _
  rw [torusScale_symm_toTorus, unitPressureQuotient_toTorus]
  rfl

theorem pressureQuotient_scale {L : ℝ} (hL : 0 < L)
    (u f : Field L) (q : TorusFourier.Torus) :
    pressureQuotient hL u f (torusScale hL q) =
      L ^ 2 * unitPressureQuotient
        ((PeriodGeometry.rescale hL).symm u) ((PeriodGeometry.rescale hL).symm f) q := by
  change L ^ 2 * unitPressureQuotient _ _ ((torusScale hL).symm (torusScale hL q)) = _
  rw [(torusScale hL).symm_apply_apply]

theorem pressure_haar_mean_zero {L : ℝ} (hL : 0 < L) (u f : Field L) :
    (∫ q, pressureQuotient hL u f q ∂PeriodFourier.haar hL) = 0 := by
  rw [← PeriodFourier.integral_scale hL]
  simp_rw [pressureQuotient_scale]
  rw [integral_const_mul, unitPressureQuotient_mean_zero, mul_zero]

/-- The same canonical constant gives zero integral for ordinary physical volume. -/
theorem pressure_volume_integral_zero {L : ℝ} (hL : 0 < L) (u f : Field L) :
    (∫ q, pressureQuotient hL u f q ∂PeriodVolumeNormalization.volume hL) = 0 := by
  rw [PeriodVolumeNormalization.integral_volume, pressure_haar_mean_zero, smul_zero]

def velocityPressureRhs {L : ℝ} (hL : 0 < L) (r ν : ℝ)
    (u f : Field L) : Space hL r :=
  realize hL r f - ν • realize hL r (PeriodControl.laplacianField u) -
    realize hL r (PeriodControl.transportField u u) - realize hL r (pressureGradient hL u f)

theorem velocityPressureRhs_rescale {L : ℝ} (hL : 0 < L) (r ν : ℝ)
    (u f : RealSmoothSobolev.SmoothField) :
    velocityPressureRhs hL r ν (PeriodGeometry.rescale hL u) (PeriodGeometry.rescale hL f) =
      PeriodRealSobolev.rescale hL r (PhysicalPressureRecovery.velocityPressureRhs
        r (ν / L ^ 2) u f) := by
  apply (coordinate hL r).injective
  have hc (c : ℝ) (v : Space hL r) :
      coordinate hL r (c • v) = c • coordinate hL r v :=
    ((coordinate hL r).restrictScalars ℝ).map_smul c v
  simp only [velocityPressureRhs, map_sub, hc, coordinate_realize, pressureGradient_rescale,
    PeriodGeometry.pullback_rescale, PeriodControl.pullback_laplacian_rescale,
    PeriodControl.pullback_transport_rescale, map_smul, coordinate_rescale,
    PhysicalPressureRecovery.velocityPressureRhs, smul_smul]
  have he : ν * L⁻¹ = L * (ν / L ^ 2) := by field_simp
  rw [he, mul_comm (ν / L ^ 2) L]

/-- Equality with the genuine projected equation, retaining the literal
physical force and the gradient of the actual normalized real pressure. -/
theorem rhs_eq_velocityPressureRhs {L : ℝ} (hL : 0 < L) (r ν : ℝ)
    (u f : Field L) :
    PeriodRoughTrajectories.rhs hL r ν u f = velocityPressureRhs hL r ν u f := by
  obtain ⟨v, rfl⟩ := (PeriodGeometry.rescale hL).surjective u
  obtain ⟨g, rfl⟩ := (PeriodGeometry.rescale hL).surjective f
  rw [PeriodRoughTrajectories.rhs_rescale, velocityPressureRhs_rescale,
    PhysicalPressureRecovery.rhsReal_eq_velocityPressureRhs]

/-- Continuous lowering to the actual period-L order-zero space. -/
def toZero {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) :
    Space hL r →L[ℂ] Space hL ((0 : ℕ) : ℝ) :=
  (coordinateIsometry hL ((0 : ℕ) : ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((PhysicalSobolevLowering.lower ((0 : ℕ) : ℝ) r
      (by simpa only [Nat.cast_zero] using hr)).comp
      (coordinateIsometry hL r).toContinuousLinearEquiv.toContinuousLinearMap)

theorem coordinate_toZero {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (u : Space hL r) :
    coordinate hL ((0 : ℕ) : ℝ) (toZero hL r hr u) =
      PhysicalSobolevLowering.lower ((0 : ℕ) : ℝ) r
        (by simpa only [Nat.cast_zero] using hr) (coordinate hL r u) :=
  (coordinate hL ((0 : ℕ) : ℝ)).apply_symm_apply _

@[simp] theorem toZero_realize {L : ℝ} (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r)
    (u : Field L) :
    toZero hL r hr (realize hL r u) = realize hL ((0 : ℕ) : ℝ) u := by
  apply (coordinate hL ((0 : ℕ) : ℝ)).injective
  rw [coordinate_toZero, coordinate_realize, lower_realizeReal, coordinate_realize]

theorem toZero_velocityPressureRhs {L : ℝ} (hL : 0 < L) (r ν : ℝ) (hr : 0 ≤ r)
    (u f : Field L) :
    toZero hL r hr (velocityPressureRhs hL r ν u f) =
      velocityPressureRhs hL ((0 : ℕ) : ℝ) ν u f := by
  change ((toZero hL r hr).restrictScalars ℝ) (velocityPressureRhs hL r ν u f) = _
  simp only [velocityPressureRhs, map_sub, map_smul,
    ContinuousLinearMap.coe_restrictScalars', toZero_realize]

section Trajectory

variable {L : ℝ} {hL : 0 < L} {r ν T : ℝ} {E : Submodule ℝ (Field L)}
  {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
  (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y)

include w

theorem velocity_pressure_equation (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => realize hL r (w.smoothState q))
      (velocityPressureRhs hL r ν (w.smoothState t) (w.force t)) t := by
  rw [← rhs_eq_velocityPressureRhs]
  exact w.equation t ht hs

theorem velocity_pressure_equation_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    deriv (fun q => realize hL r (w.smoothState q)) t +
      ν • realize hL r (PeriodControl.laplacianField (w.smoothState t)) +
      realize hL r (PeriodControl.transportField (w.smoothState t) (w.smoothState t)) +
      realize hL r (pressureGradient hL (w.smoothState t) (w.force t)) =
      realize hL r (w.force t) := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ (w.switches : Set ℝ) :=
    w.switches.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hnot
  rw [(velocity_pressure_equation w t ht hnot).deriv]
  unfold velocityPressureRhs
  abel

/-- The equation differentiates the actual continuous order-zero state,
not only its positive-time smooth representative. -/
theorem actual_state_velocity_pressure (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt w.state
      (velocityPressureRhs hL ((0 : ℕ) : ℝ) ν (w.smoothState t) (w.force t)) t := by
  have h := ((toZero hL r w.order_nonneg).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (velocity_pressure_equation w t ht hs)
  have hzero : HasDerivAt (fun q => realize hL ((0 : ℕ) : ℝ) (w.smoothState q))
      (velocityPressureRhs hL ((0 : ℕ) : ℝ) ν (w.smoothState t) (w.force t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', toZero_realize,
      toZero_velocityPressureRhs] using h
  apply hzero.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht.1] with q hq
  exact (w.state_matches q hq).symm

/-- The same derivative is an equality in the actual period-L Lp classes. -/
theorem actual_L2_state_velocity_pressure (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => (w.state q).val)
      (velocityPressureRhs hL ((0 : ℕ) : ℝ) ν (w.smoothState t) (w.force t)).val t := by
  exact ((inclusion hL ((0 : ℕ) : ℝ) (by simp)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (actual_state_velocity_pressure w t ht hs)

theorem actual_state_velocity_pressure_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    deriv w.state t +
      ν • realize hL ((0 : ℕ) : ℝ) (PeriodControl.laplacianField (w.smoothState t)) +
      realize hL ((0 : ℕ) : ℝ) (PeriodControl.transportField (w.smoothState t) (w.smoothState t)) +
      realize hL ((0 : ℕ) : ℝ) (pressureGradient hL (w.smoothState t) (w.force t)) =
      realize hL ((0 : ℕ) : ℝ) (w.force t) := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ (w.switches : Set ℝ) :=
    w.switches.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hnot
  rw [(actual_state_velocity_pressure w t ht hnot).deriv]
  unfold velocityPressureRhs
  abel

end Trajectory

end FlowAnalysis.PeriodRoughPressure
