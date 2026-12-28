module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.GlobalConnections
public import FlowAnalysis.LocalizedPeriodicLift
public import FlowAnalysis.PhysicalPeriodicLocalUniversality

/-!
# Passage from planar test forces to periodic forces

The local interaction argument may take place in an annulus whose center
does not lie in that annulus. This module lifts periodic forces supported
in the image of an arbitrary small ball, with no restriction on its center.
The lift has the same integral and reproduces the periodic force exactly.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.LocalLift

open Set MeasureTheory FlowAnalysis FlowAnalysis.Periodization
open FlowAnalysis.LocalTorusForcing FlowAnalysis.TorusFourier
open FlowAnalysis.LocalizedPeriodicLift FlowAnalysis.PhysicalMean
open FlowAnalysis.RealSmoothSobolev FlowAnalysis.PhysicalControlReachability
open FlowAnalysis.DistributionVortex
open FlowAnalysis.PeriodicVortices
open FlowAnalysis.LocalCoreTransport

abbrev Plane := ℝ × ℝ

theorem periodize_translate (f : Plane → ℝ) (c p : Plane) :
    periodize 1 (fun x => f (x-c)) p = periodize 1 f (p-c) := by
  unfold periodize
  congr 1
  funext n
  abel_nf

def centeredCutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) (c : Plane) (p : Plane) : ℝ :=
  cutoff hr hrR (p-c)

def lift {r R : ℝ} (hr : 0 < r) (hrR : r < R) (c : Plane)
    (H : Plane → Plane) (p : Plane) : Plane := centeredCutoff hr hrR c p • H p

theorem lift_contDiff {r R : ℝ} (hr : 0 < r) (hrR : r < R) (c : Plane)
    {H : Plane → Plane} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (lift hr hrR c H) :=
  ((cutoff hr hrR).contDiff.comp (contDiff_id.sub contDiff_const)).smul hH

theorem lift_tsupport_subset_closedBall {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (c : Plane) (H : Plane → Plane) :
    tsupport (lift hr hrR c H) ⊆ Metric.closedBall c ((r+R)/2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  have hn : cutoff hr hrR (p-c) ≠ 0 := by
    intro hz
    exact hp (by simp [lift, centeredCutoff, hz])
  simpa only [Metric.mem_closedBall, dist_eq_norm] using cutoff_support_norm hr hrR (p-c) hn

theorem lift_tsupport_subset_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (c : Plane) (H : Plane → Plane) : tsupport (lift hr hrR c H) ⊆ Metric.ball c R := by
  intro p hp
  have h := lift_tsupport_subset_closedBall hr hrR c H hp
  change dist p c ≤ (r+R)/2 at h
  change dist p c < R
  linarith

theorem lift_hasCompactSupport {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (c : Plane) (H : Plane → Plane) : HasCompactSupport (lift hr hrR c H) :=
  (isCompact_closedBall c ((r+R)/2)).of_isClosed_subset (isClosed_tsupport _)
    (lift_tsupport_subset_closedBall hr hrR c H)

theorem cutoff_sum_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1/2)
    (c : Plane) (H : SmoothField)
    (hs : tsupport (quotient H (smooth H) (periodic H)) ⊆
      toTorus '' Metric.closedBall c r) (p : Plane) (hn : (H : Plane → Plane) p ≠ 0) :
    periodize 1 (centeredCutoff hr hrR c) p = 1 := by
  have hnot : quotient H (smooth H) (periodic H) (toTorus p) ≠ 0 := by
    simpa only [quotient_toTorus] using hn
  obtain ⟨q,hball,he⟩ := hs (subset_tsupport _ hnot)
  obtain ⟨n,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles p q).mp he.symm
  rw [periodize_shift]
  change periodize 1 (fun x => cutoff hr hrR (x-c)) q = 1
  rw [periodize_translate]
  have hnorm : ‖q-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hball
  rw [periodize_eq_of_support_margin zero_lt_one (cutoff_support_norm hr hrR) (q-c)
    (by linarith)]
  exact (cutoff hr hrR).one_of_mem_closedBall
    (by simpa only [Metric.mem_closedBall,dist_zero_right,cutoff] using hnorm)

theorem periodize_lift {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1/2)
    (c : Plane) (H : SmoothField)
    (hs : tsupport (quotient H (smooth H) (periodic H)) ⊆
      toTorus '' Metric.closedBall c r) :
    PeriodicVortices.periodizeVector 1 (lift hr hrR c H) = (H : Plane → Plane) := by
  funext p
  have h₁ : periodize 1 (fun q => (lift hr hrR c H q).1) p =
      periodize 1 (centeredCutoff hr hrR c) p * ((H : Plane → Plane) p).1 :=
    LocalCoreTransport.periodize_mul_periodic 1 (centeredCutoff hr hrR c)
      (fun q => ((H : Plane → Plane) q).1)
      (fun q n => congrArg Prod.fst (periodic H q n)) p
  have h₂ : periodize 1 (fun q => (lift hr hrR c H q).2) p =
      periodize 1 (centeredCutoff hr hrR c) p * ((H : Plane → Plane) p).2 :=
    LocalCoreTransport.periodize_mul_periodic 1 (centeredCutoff hr hrR c)
      (fun q => ((H : Plane → Plane) q).2)
      (fun q n => congrArg Prod.snd (periodic H q n)) p
  by_cases hn : (H : Plane → Plane) p = 0
  · apply Prod.ext
    · change periodize 1 (fun q => (lift hr hrR c H q).1) p = _
      rw [h₁,hn]
      simp
    · change periodize 1 (fun q => (lift hr hrR c H q).2) p = _
      rw [h₂,hn]
      simp
  · have hone := cutoff_sum_one hr hrR hR c H hs p hn
    apply Prod.ext
    · change periodize 1 (fun q => (lift hr hrR c H q).1) p = _
      rw [h₁,hone,one_mul]
    · change periodize 1 (fun q => (lift hr hrR c H q).2) p = _
      rw [h₂,hone,one_mul]

theorem integral_lift {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1/2)
    (c : Plane) (H : SmoothField)
    (hs : tsupport (quotient H (smooth H) (periodic H)) ⊆
      toTorus '' Metric.closedBall c r) :
    (∫ p, lift hr hrR c H p) = physicalMean (H : Plane → Plane) := by
  have hperiod := periodize_lift hr hrR hR c H hs
  have hc := lift_hasCompactSupport hr hrR c (H : Plane → Plane)
  have hcont := (lift_contDiff hr hrR c (smooth H)).continuous
  have hi : Integrable (lift hr hrR c H) := hcont.integrable_of_hasCompactSupport hc
  apply Prod.ext
  · rw [fst_integral hi, physicalMean_fst H (smooth H).continuous]
    change (∫ p, (lift hr hrR c H p).1) =
      ∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1,1), ((H : Plane → Plane) p).1
    have hh := PeriodizationUnfolding.integral_periodize_closedCell hcont.fst
      (compactSupport_first hc) 0 0
    have he : periodize 1 (fun q => (lift hr hrR c H q).1) =
      fun q => ((H : Plane → Plane) q).1 := congrArg (fun f => fun q => (f q).1) hperiod
    simpa only [zero_add,he] using hh.symm
  · rw [snd_integral hi, physicalMean_snd H (smooth H).continuous]
    change (∫ p, (lift hr hrR c H p).2) =
      ∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1,1), ((H : Plane → Plane) p).2
    have hh := PeriodizationUnfolding.integral_periodize_closedCell hcont.snd
      (compactSupport_second hc) 0 0
    have he : periodize 1 (fun q => (lift hr hrR c H q).2) =
      fun q => ((H : Plane → Plane) q).2 := congrArg (fun f => fun q => (f q).2) hperiod
    simpa only [zero_add,he] using hh.symm

/-- Local planar forces on O supply the exact local premise of the global
return argument on the quotient image of any sufficiently small inner ball. -/
theorem local_forcing_available {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) (O : Set Plane)
    (hlocal : ∀ v : VectorTests O, (∫ p, vectorField v p) = 0 →
      (reachability D m E).Available (SobolevLocalForcing.forcing m O v))
    (c : Plane) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1/2)
    (hball : Metric.ball c R ⊆ O) :
    GlobalConnections.LocalForcingAvailable D m E (toTorus '' Metric.ball c r) := by
  intro H hs hm
  have hsupport : tsupport (quotient H (smooth H) (periodic H)) ⊆
      toTorus '' Metric.closedBall c r :=
    hs.trans (Set.image_mono Metric.ball_subset_closedBall)
  let g := lift hr hrR c (H : Plane → Plane)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := lift_contDiff hr hrR c (smooth H)
  have hc : HasCompactSupport g := lift_hasCompactSupport hr hrR c H
  have hgs : tsupport g ⊆ O := (lift_tsupport_subset_ball hr hrR c H).trans hball
  have hperiod : PeriodicVortices.periodizeVector 1 g = (H : Plane → Plane) :=
    periodize_lift hr hrR hR c H hsupport
  have hmean : (∫ p, g p) = 0 := (integral_lift hr hrR hR c H hsupport).trans hm
  have hav := hlocal (vectorTestOfSmoothCompact hg hc hgs) hmean
  rw [PhysicalPeriodicLocalUniversality.forcing_eq_projection_realize
    m g hg hc hgs H hperiod] at hav
  exact hav

/-- A nonempty open planar control set contains a ball with a support
margin smaller than half the period. Its quotient image is open and nonempty. -/
theorem exists_control_region {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty)
    (hlocal : ∀ v : VectorTests O, (∫ p, vectorField v p) = 0 →
      (reachability D m E).Available (SobolevLocalForcing.forcing m O v)) :
    ∃ ω : Set Torus, IsOpen ω ∧ ω.Nonempty ∧
      GlobalConnections.LocalForcingAvailable D m E ω := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp hO c hc
  let R := min (s/2) (1/4)
  have hRpos : 0 < R := lt_min (by positivity) (by norm_num)
  have hRs : R ≤ s/2 := min_le_left _ _
  have hRsmall : R < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hinner : 0 < R/2 := by positivity
  have hmargin : R/2 < R := by linarith
  have hball : Metric.ball c R ⊆ O := by
    apply Set.Subset.trans _ hsub
    exact Metric.ball_subset_ball (by linarith)
  refine ⟨toTorus '' Metric.ball c (R/2), ?_, ?_, ?_⟩
  · exact PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball
  · exact ⟨toTorus c,c,Metric.mem_ball_self hinner,rfl⟩
  · exact local_forcing_available D m E O hlocal c hinner hmargin hRsmall hball

/-- Actual prescribed-time control from the local test-force criterion.
All PDE existence, regularity, mean preservation, return geometry,
periodization, replacement and scalar-coordinate results are supplied by
proved constructions. The local control criterion is still an explicit
hypothesis, to be established for a chosen actuator family. -/
theorem exact_time_controls_of_local_tests {ν : ℝ} (hν : 0 < ν) {N : ℕ}
    (m : ℕ) (hm : 4 ≤ m) (g : Fin N → SmoothField) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty)
    (hlocal : ∀ v : VectorTests O, (∫ p, vectorField v p) = 0 →
      (reachability (ConstructedSmoothEvolution.freeData ν hν) m
        (PhysicalActuatorCoefficients.physicalSpan g)).Available
          (SobolevLocalForcing.forcing m O v))
    (v₀ v₁ : SmoothField)
    (h₀ : ∀ p, PhysicalStress.divergence (v₀ : Plane → Plane) p = 0)
    (h₁ : ∀ p, PhysicalStress.divergence (v₁ : Plane → Plane) p = 0)
    (hmean : physicalMean (v₁ : Plane → Plane) = physicalMean (v₀ : Plane → Plane))
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ y : TorusSobolev.Sobolev (m : ℝ),
      ∃ w : PhysicalControlWords.Trajectory m ν
        (PhysicalActuatorCoefficients.physicalSpan g) T (realize m v₀) y,
      ∃ c : ℝ → Fin N → ℝ,
        PhysicalActuatorCoefficients.IsAdmissible T w.switches c ∧
        (∀ t, w.force t = ∑ i, c t i • g i) ∧ ‖y - realize m v₁‖ < ε := by
  obtain ⟨ω,ho,hn,hl⟩ := exists_control_region
    (ConstructedSmoothEvolution.freeData ν hν) m
    (PhysicalActuatorCoefficients.physicalSpan g) hO hne hlocal
  exact GlobalConnections.exact_time_controls_of_local hν m hm g ho hn hl
    v₀ v₁ h₀ h₁ hmean T ε hT hε

end ControlFoundations.LocalLift
