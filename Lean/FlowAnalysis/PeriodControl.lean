module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodDifferential
public import FlowAnalysis.PeriodSobolevNorm
public import FlowAnalysis.PhysicalControlWords
public import FlowAnalysis.PhysicalTranslatedControl

@[expose] public section

/-!
# Actual physical controlled trajectories after changing the period

The period-L right-hand side is built from the actual physical negative
Laplacian and actual convection, and the full Fourier Leray projection.
The coefficients of its realization have already been identified with
genuine period-L Haar integrals. Its coordinate Sobolev topology is
equivalent to the physical Fourier topology by proved two-sided bounds.

An existing actual unit-period trajectory at viscosity `ν/L²` transports
to viscosity `ν` at exactly the same times. Its state and force are literal
rescaled physical fields, and the finite switching set is unchanged. No
period-L solution existence assumption is introduced.
-/

noncomputable section

namespace FlowAnalysis.PeriodControl

open Set Filter MeasureTheory PeriodGeometry PeriodFourier PeriodDifferential
open TorusSobolev PhysicalStress ViscousProfiles CoreTransportSobolev
open scoped Topology

abbrev Plane := ℝ × ℝ

def laplacianField {L : ℝ} (u : Field L) : Field L :=
  ⟨negativeLaplacian u, negativeLaplacian_contDiff (PeriodGeometry.smooth u),
    negativeLaplacian_periodic (PeriodGeometry.periodic u)⟩

def transportField {L : ℝ} (u v : Field L) : Field L :=
  ⟨transport u v, transport_contDiff (PeriodGeometry.smooth u) (PeriodGeometry.smooth v), by
    intro p n
    unfold transport
    rw [PeriodGeometry.periodic, ← fderiv_comp_add_right]
    congr 2
    exact funext (fun q => PeriodGeometry.periodic v q n)⟩

theorem pullback_laplacian_rescale {L : ℝ} (hL : 0 < L)
    (v : RealSmoothSobolev.SmoothField) :
    PeriodGeometry.pullback hL (laplacianField (rescale hL v)) =
      L⁻¹ • PhysicalTranslatedControl.laplacianField v := by
  apply Subtype.ext
  funext p
  change negativeLaplacian (rescale hL v : Plane → Plane) (L • p) =
    L⁻¹ • negativeLaplacian (v : Plane → Plane) p
  rw [negativeLaplacian_rescale, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

theorem pullback_transport_rescale {L : ℝ} (hL : 0 < L)
    (u v : RealSmoothSobolev.SmoothField) :
    PeriodGeometry.pullback hL (transportField (rescale hL u) (rescale hL v)) =
      L • PhysicalTranslatedControl.transportField u v := by
  apply Subtype.ext
  funext p
  change transport (rescale hL u : Plane → Plane) (rescale hL v : Plane → Plane) (L • p) =
    L • transport (u : Plane → Plane) (v : Plane → Plane) p
  rw [transport_rescale, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

/-- The projected equation uses the genuine spatial operators on period-L fields. -/
def rhs {L : ℝ} (hL : 0 < L) (m : ℕ) (ν : ℝ) (u f : Field L) : Sobolev (m : ℝ) :=
  projection (m : ℝ) (realize hL m f) - ν • realize hL m (laplacianField u) -
    projection (m : ℝ) (realize hL m (transportField u u))

theorem rhs_rescale {L : ℝ} (hL : 0 < L) (m : ℕ) (ν : ℝ)
    (u f : RealSmoothSobolev.SmoothField) :
    rhs hL m ν (rescale hL u) (rescale hL f) =
      L • PhysicalControlReachability.rhs m (ν / L ^ 2) u f := by
  have hp (c : ℝ) (v : Sobolev (m : ℝ)) :
      projection (m : ℝ) (c • v) = c • projection (m : ℝ) v :=
    ((projection (m : ℝ)).restrictScalars ℝ).map_smul c v
  have hLap : realize hL m (laplacianField (rescale hL u)) =
      L⁻¹ • viscousSobolev m u (RealSmoothSobolev.smooth u)
        (RealSmoothSobolev.periodic u) := by
    change RealSmoothSobolev.realize m
      (PeriodGeometry.pullback hL (laplacianField (rescale hL u))) = _
    rw [pullback_laplacian_rescale, map_smul]
    rfl
  have hB : projection (m : ℝ)
      (realize hL m (transportField (rescale hL u) (rescale hL u))) =
      L • PhysicalQuadratic.selfConvection m u (RealSmoothSobolev.smooth u)
        (RealSmoothSobolev.periodic u) := by
    change projection (m : ℝ) (RealSmoothSobolev.realize m
      (PeriodGeometry.pullback hL (transportField (rescale hL u) (rescale hL u)))) = _
    rw [pullback_transport_rescale, map_smul, hp]
    rfl
  rw [rhs, realize_rescale, hp, hLap, hB, PhysicalControlReachability.rhs,
    smul_sub, smul_sub, smul_smul, smul_smul]
  have he : ν * L⁻¹ = L * (ν / L ^ 2) := by field_simp
  rw [he]

def space {L : ℝ} (hL : 0 < L) (E : Submodule ℝ RealSmoothSobolev.SmoothField) :
    Submodule ℝ (Field L) := E.map (rescale hL).toLinearMap

theorem space_span {L : ℝ} (hL : 0 < L) {ι : Type*}
    (g : ι → RealSmoothSobolev.SmoothField) :
    space hL (Submodule.span ℝ (Set.range g)) =
      Submodule.span ℝ (Set.range (fun i => rescale hL (g i))) := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  rfl

/-- A literal period-L piecewise classical physical controlled trajectory.
The equation is in the genuine Fourier coordinates identified by PeriodFourier. -/
structure Trajectory {L : ℝ} (hL : 0 < L) (m : ℕ) (ν : ℝ)
    (E : Submodule ℝ (Field L)) (T : ℝ) (x y : Sobolev (m : ℝ)) where
  duration_nonneg : 0 ≤ T
  state : ℝ → Field L
  force : ℝ → Field L
  switches : Finset ℝ
  state_continuous : Continuous (fun t => realize hL m (state t))
  force_measurable : StronglyMeasurable (fun t => realize hL m (force t))
  force_continuous : ∀ t, t ∉ switches → ContinuousAt (fun r => realize hL m (force r)) t
  force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realize hL m (force t)‖ ≤ C
  force_mem : ∀ t, force t ∈ E
  state_divergence : ∀ t p, divergence (state t : Plane → Plane) p = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches →
    HasDerivAt (fun r => realize hL m (state r)) (rhs hL m ν (state t) (force t)) t
  initial : realize hL m (state 0) = x
  terminal : realize hL m (state T) = y

/-- Changing the stated endpoint coordinates or enlarging the force space
does not change either physical curve. -/
def Trajectory.relabel {L : ℝ} {hL : 0 < L} {m : ℕ} {ν T : ℝ}
    {E F : Submodule ℝ (Field L)} {x y x' y' : Sobolev (m : ℝ)}
    (w : Trajectory hL m ν E T x y) (hEF : E ≤ F) (hx : x = x') (hy : y = y') :
    Trajectory hL m ν F T x' y' :=
  {w with
    force_mem := fun t => hEF (w.force_mem t)
    initial := w.initial.trans hx
    terminal := w.terminal.trans hy}

/-- Rescaling an actual trajectory keeps exactly the same time interval. -/
def trajectoryRescale {L : ℝ} (hL : 0 < L) {m : ℕ} {ν T : ℝ}
    {E : Submodule ℝ RealSmoothSobolev.SmoothField} {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m (ν / L ^ 2) E T x y) :
    Trajectory hL m ν (space hL E) T (L • x) (L • y) where
  duration_nonneg := w.duration_nonneg
  state := fun t => rescale hL (w.state t)
  force := fun t => rescale hL (w.force t)
  switches := w.switches
  state_continuous := by
    simpa only [realize_rescale, Pi.smul_def] using w.state_continuous.const_smul L
  force_measurable := by
    simpa only [realize_rescale, Pi.smul_def] using w.force_measurable.const_smul L
  force_continuous := by
    intro t ht
    simpa only [realize_rescale, Pi.smul_def] using (w.force_continuous t ht).const_smul L
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨L * C, mul_nonneg hL.le hC, ?_⟩
    intro t
    rw [realize_rescale, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (hb t) hL.le
  force_mem := fun t => ⟨w.force t, w.force_mem t, rfl⟩
  state_divergence := by
    intro t p
    rw [divergence_rescale]
    exact w.state_divergence t _
  equation := by
    intro t ht hs
    simpa only [realize_rescale, rhs_rescale, Pi.smul_def] using (w.equation t ht hs).const_smul L
  initial := by rw [realize_rescale, w.initial]
  terminal := by rw [realize_rescale, w.terminal]

theorem trajectoryRescale_reconstruction {L : ℝ} (hL : 0 < L)
    {m N : ℕ} {ν T : ℝ} {E : Submodule ℝ RealSmoothSobolev.SmoothField}
    {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m (ν / L ^ 2) E T x y)
    (g : Fin N → RealSmoothSobolev.SmoothField) (c : ℝ → Fin N → ℝ)
    (hrec : ∀ t, w.force t = ∑ i, c t i • g i) (t : ℝ) :
    (trajectoryRescale hL w).force t = ∑ i, c t i • rescale hL (g i) := by
  change rescale hL (w.force t) = _
  rw [hrec, map_sum]
  simp only [map_smul]

theorem divergence_normalize {L : ℝ} (hL : 0 < L) (u : Field L) (p : Plane) :
    divergence ((rescale hL).symm u : Plane → Plane) p = divergence u (L • p) := by
  have hh := divergence_rescale hL ((rescale hL).symm u) (L • p)
  rw [(rescale hL).apply_symm_apply, smul_smul, inv_mul_cancel₀ hL.ne', one_smul] at hh
  exact hh.symm

theorem mean_normalize_eq {L : ℝ} (hL : 0 < L) (u v : Field L)
    (hmean : PeriodFourier.physicalMean hL u = PeriodFourier.physicalMean hL v) :
    PhysicalMean.physicalMean ((rescale hL).symm u) =
      PhysicalMean.physicalMean ((rescale hL).symm v) := by
  have hu := physicalMean_rescale hL ((rescale hL).symm u)
  have hv := physicalMean_rescale hL ((rescale hL).symm v)
  rw [(rescale hL).apply_symm_apply] at hu hv
  have hh : L • PhysicalMean.physicalMean ((rescale hL).symm u) =
      L • PhysicalMean.physicalMean ((rescale hL).symm v) := hu.symm.trans (hmean.trans hv)
  exact (smul_right_injective _ hL.ne') hh

theorem rescale_zero_outside {L : ℝ} (hL : 0 < L)
    {ω : Set (PeriodGeometry.Torus L)} (v : RealSmoothSobolev.SmoothField)
    (hv : ∀ p, LocalTorusForcing.toTorus p ∉ (torusScale hL) ⁻¹' ω →
      (v : Plane → Plane) p = 0) (p : Plane) (hp : PeriodGeometry.toTorus L p ∉ ω) :
    (rescale hL v : Plane → Plane) p = 0 := by
  rw [rescale_apply, hv, smul_zero]
  intro hh
  apply hp
  change torusScale hL (LocalTorusForcing.toTorus (L⁻¹ • p)) ∈ ω at hh
  rw [torusScale_toTorus, smul_smul, mul_inv_cancel₀ hL.ne', one_smul] at hh
  exact hh

/-- The endpoint error is measured in the actual physical Fourier norm. -/
theorem trajectoryRescale_endpoint_error_le {L : ℝ} (hL : 0 < L)
    {m : ℕ} {ν T : ℝ} {E : Submodule ℝ RealSmoothSobolev.SmoothField}
    {x y : Sobolev (m : ℝ)}
    (w : PhysicalControlWords.Trajectory m (ν / L ^ 2) E T x y) (u₁ : Field L) :
    PeriodSobolevNorm.norm hL m ((trajectoryRescale hL w).state T - u₁) ≤
      PeriodSobolevNorm.upper L m * L *
        ‖y - RealSmoothSobolev.realize m ((rescale hL).symm u₁)‖ := by
  have he : (trajectoryRescale hL w).state T - u₁ =
      rescale hL (w.state T - (rescale hL).symm u₁) := by
    rw [map_sub, (rescale hL).apply_symm_apply]
    rfl
  rw [he]
  have hh := PeriodSobolevNorm.norm_rescale_le hL m (w.state T - (rescale hL).symm u₁)
  rw [(RealSmoothSobolev.realize m).map_sub, w.terminal] at hh
  exact hh

end FlowAnalysis.PeriodControl
