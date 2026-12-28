module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodRealSobolev
public import FlowAnalysis.PeriodControl
public import FlowAnalysis.RoughPhysicalTrajectories

@[expose] public section

/-!
# Rough physical controlled trajectories on the genuine period-L torus

The initial trace is an actual period-L L2 equivalence class. Positive-time
values are literal smooth period-L physical fields. The equation uses their
actual planar Laplacian and convection, with the proved Fourier Leray
projection, in the genuine period-L rough Sobolev space. The transfer keeps
time and the switching set unchanged and introduces no new PDE hypothesis.
-/

noncomputable section

namespace FlowAnalysis.PeriodRoughTrajectories

open Set MeasureTheory PeriodGeometry PeriodRealSobolev TorusSobolev
open RealOrderPhysicalTrajectories PhysicalStress

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Actual period-L Leray projection, conjugated by the proved Lp pullback. -/
def projection {L : ℝ} (hL : 0 < L) (r : ℝ) :
    Space hL r →L[ℂ] Space hL r :=
  (coordinateIsometry hL r).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((TorusSobolev.projection r).comp
      (coordinateIsometry hL r).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem coordinate_projection {L : ℝ} (hL : 0 < L) (r : ℝ)
    (u : Space hL r) :
    coordinate hL r (projection hL r u) = TorusSobolev.projection r (coordinate hL r u) :=
  (coordinate hL r).apply_symm_apply _

theorem projection_coefficient {L : ℝ} (hL : 0 < L) (r : ℝ)
    (u : Space hL r) (k : FourierLeray.Frequency) :
    PeriodL2.coefficient hL (projection hL r u).val k =
      FourierLeray.multiplier k (PeriodL2.coefficient hL u.val k) := by
  rw [PeriodL2.coefficient_pullback, PeriodL2.coefficient_pullback]
  change TorusFourier.fourier (coordinate hL r (projection hL r u)).val k = _
  rw [coordinate_projection, TorusSobolev.projection_underlying,
    TorusFourier.leray_coefficient, coordinate_underlying]

/-- The right-hand side differentiates the physical fields before realizing
them in the actual quotient Sobolev space. -/
def rhs {L : ℝ} (hL : 0 < L) (r ν : ℝ) (u f : Field L) : Space hL r :=
  projection hL r (realize hL r f) - ν • realize hL r (PeriodControl.laplacianField u) -
    projection hL r (realize hL r (PeriodControl.transportField u u))

theorem rhs_rescale {L : ℝ} (hL : 0 < L) (r ν : ℝ)
    (u f : RealSmoothSobolev.SmoothField) :
    rhs hL r ν (PeriodGeometry.rescale hL u) (PeriodGeometry.rescale hL f) =
      PeriodRealSobolev.rescale hL r (rhsReal r (ν / L ^ 2) u f) := by
  apply (coordinate hL r).injective
  have hc (c : ℝ) (v : Space hL r) :
      coordinate hL r (c • v) = c • coordinate hL r v :=
    ((coordinate hL r).restrictScalars ℝ).map_smul c v
  have hp (c : ℝ) (v : Sobolev r) :
      TorusSobolev.projection r (c • v) = c • TorusSobolev.projection r v :=
    ((TorusSobolev.projection r).restrictScalars ℝ).map_smul c v
  simp only [rhs, map_sub, hc, coordinate_projection, coordinate_realize,
    PeriodGeometry.pullback_rescale, PeriodControl.pullback_laplacian_rescale,
    PeriodControl.pullback_transport_rescale, map_smul, hp, coordinate_rescale,
    rhsReal, smul_smul]
  have he : ν * L⁻¹ = L * (ν / L ^ 2) := by field_simp
  rw [he, mul_comm (ν / L ^ 2) L]

structure Trajectory {L : ℝ} (hL : 0 < L) (r ν : ℝ)
    (E : Submodule ℝ (Field L)) (T : ℝ) (x : Space hL ((0 : ℕ) : ℝ)) (y : Space hL r) where
  order_nonneg : 0 ≤ r
  duration_pos : 0 < T
  state : ℝ → Space hL ((0 : ℕ) : ℝ)
  state_continuous : Continuous state
  smoothState : ℝ → Field L
  state_matches : ∀ t, 0 < t → realize hL ((0 : ℕ) : ℝ) (smoothState t) = state t
  force : ℝ → Field L
  switches : Finset ℝ
  force_measurable : StronglyMeasurable (fun t => realize hL r (force t))
  force_continuous : ∀ t, t ∉ switches → ContinuousAt (fun q => realize hL r (force q)) t
  force_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realize hL r (force t)‖ ≤ C
  force_mem : ∀ t, force t ∈ E
  state_divergence : ∀ t, 0 < t → ∀ p, divergence (smoothState t : Plane → Plane) p = 0
  equation : ∀ t ∈ Ioo 0 T, t ∉ switches →
    HasDerivAt (fun q => realize hL r (smoothState q)) (rhs hL r ν (smoothState t) (force t)) t
  initial : state 0 = x
  terminal : realize hL r (smoothState T) = y

def Trajectory.relabel {L : ℝ} {hL : 0 < L} {r ν T : ℝ}
    {E F : Submodule ℝ (Field L)} {x x' : Space hL ((0 : ℕ) : ℝ)} {y y' : Space hL r}
    (w : Trajectory hL r ν E T x y) (hEF : E ≤ F) (hx : x = x') (hy : y = y') :
    Trajectory hL r ν F T x' y' :=
  {w with
    force_mem := fun t => hEF (w.force_mem t)
    initial := w.initial.trans hx
    terminal := w.terminal.trans hy}

set_option maxHeartbeats 800000 in
/-- Transport of the actual rough velocity, not only of its smooth endpoints. -/
def trajectoryRescale {L : ℝ} (hL : 0 < L) {r ν T : ℝ}
    {E : Submodule ℝ RealSmoothSobolev.SmoothField}
    {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
    (w : RoughPhysicalTrajectories.Trajectory r (ν / L ^ 2) E T x y) :
    Trajectory hL r ν (PeriodControl.space hL E) T
      (PeriodRealSobolev.rescale hL ((0 : ℕ) : ℝ) x) (PeriodRealSobolev.rescale hL r y) where
  order_nonneg := w.order_nonneg
  duration_pos := w.duration_pos
  state := fun t => PeriodRealSobolev.rescale hL ((0 : ℕ) : ℝ) (w.state t)
  state_continuous := (PeriodRealSobolev.rescale hL ((0 : ℕ) : ℝ)).continuous.comp w.state_continuous
  smoothState := fun t => PeriodGeometry.rescale hL (w.smoothState t)
  state_matches := by
    intro t ht
    rw [realize_rescale, realizeReal_nat, w.state_matches t ht]
  force := fun t => PeriodGeometry.rescale hL (w.force t)
  switches := w.switches
  force_measurable := by
    simpa only [realize_rescale, Function.comp_def] using
      (PeriodRealSobolev.rescale hL r).continuous.comp_stronglyMeasurable w.force_measurable
  force_continuous := by
    intro t ht
    simpa only [realize_rescale, Function.comp_def] using
      (PeriodRealSobolev.rescale hL r).continuous.continuousAt.comp (w.force_continuous t ht)
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨L * C, mul_nonneg hL.le hC, fun t => ?_⟩
    rw [realize_rescale, norm_rescale]
    exact mul_le_mul_of_nonneg_left (hb t) hL.le
  force_mem := fun t => ⟨w.force t, w.force_mem t, rfl⟩
  state_divergence := by
    intro t ht p
    rw [PeriodDifferential.divergence_rescale]
    exact w.state_divergence t ht _
  equation := by
    intro t ht hs
    simpa only [realize_rescale, rhs_rescale, Function.comp_def] using
      (PeriodRealSobolev.rescale hL r).hasFDerivAt.comp_hasDerivAt t (w.equation t ht hs)
  initial := by rw [w.initial]
  terminal := by rw [realize_rescale, w.terminal]

theorem trajectoryRescale_coefficients {L : ℝ} (hL : 0 < L)
    {r ν T : ℝ} {E : Submodule ℝ RealSmoothSobolev.SmoothField}
    {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
    (w : RoughPhysicalTrajectories.Trajectory r (ν / L ^ 2) E T x y)
    {N : ℕ} (g : Fin N → RealSmoothSobolev.SmoothField) (c : ℝ → Fin N → ℝ)
    (hrec : ∀ t, w.force t = ∑ i, c t i • g i) (t : ℝ) :
    (trajectoryRescale hL w).force t = ∑ i, c t i • PeriodGeometry.rescale hL (g i) := by
  change PeriodGeometry.rescale hL (w.force t) = _
  rw [hrec, map_sum]
  simp only [map_smul]

/-- Continuity is in the genuine initial L2 norm, including time zero. -/
theorem initial_trace {L : ℝ} {hL : 0 < L} {r ν T : ℝ}
    {E : Submodule ℝ (Field L)} {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
    (w : Trajectory hL r ν E T x y) :
    Filter.Tendsto (fun t => (w.state t).val) (nhds 0) (nhds x.val) := by
  have h := (inclusion hL ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp w.state_continuous
  change Continuous (fun t => (w.state t).val) at h
  have hh := h.tendsto 0
  rw [w.initial] at hh
  exact hh

theorem force_volume_bounded {L : ℝ} {hL : 0 < L} {r ν T : ℝ}
    {E : Submodule ℝ (Field L)} {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
    (w : Trajectory hL r ν E T x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      volumeNorm hL r w.order_nonneg (realize hL r (w.force t)) ≤ C := by
  obtain ⟨C, hC, hb⟩ := w.force_bounded
  refine ⟨L * (PeriodRealWeights.upper L r * C),
    mul_nonneg hL.le (mul_nonneg (PeriodRealWeights.upper_pos L r).le hC), fun t => ?_⟩
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact (physicalNorm_le hL r w.order_nonneg _).trans
    (mul_le_mul_of_nonneg_left (hb t) (PeriodRealWeights.upper_pos L r).le)

end FlowAnalysis.PeriodRoughTrajectories
