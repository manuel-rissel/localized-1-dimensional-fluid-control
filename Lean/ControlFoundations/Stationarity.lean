module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Profiles
public import FlowAnalysis.CoreProfileExpansion

/-!
# Stationarity of A and F separately

The medium vortex and the small vortex in F have disjoint
planar supports. A common support bound excludes intersections between their
different periodic copies. Their mixed stresses therefore vanish on the torus.
The physical stress-divergence identity and the quadratic expansion reduce
stationarity of the composite to the already proved radial pressure identities.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Stationarity

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions Profiles

abbrev Plane := ℝ × ℝ

/-- Two fields supported in disjoint closed balls cannot be simultaneously
nonzero at the same point. The norm may be the product norm. -/
theorem disjoint_of_separated {u v : Plane → Plane} {c d : Plane} {r s : ℝ}
    (hu : ∀ p, u p ≠ 0 → ‖p-c‖ ≤ r)
    (hv : ∀ p, v p ≠ 0 → ‖p-d‖ ≤ s)
    (hsep : r+s < ‖c-d‖) (p : Plane) : u p = 0 ∨ v p = 0 := by
  by_cases hp : u p = 0
  · exact Or.inl hp
  right
  by_contra hq
  have ht : ‖c-d‖ ≤ ‖p-d‖ + ‖p-c‖ := by
    calc
      ‖c-d‖ = ‖(p-d)-(p-c)‖ := by congr 1; abel
      _ ≤ ‖p-d‖ + ‖p-c‖ := norm_sub_le _ _
  have hpu := hu p hp
  have hpv := hv p hq
  linarith

/-- Disjointness of planar supports persists at the level of the mixed
periodic stress when the common support radius is less than half a period. -/
theorem mixedStress_periodize_eq_zero {L B : ℝ} (hL : 0 < L)
    (hsmall : 2*B < L) {u v : Plane → Plane}
    (hu : ∀ p, u p ≠ 0 → ‖p‖ ≤ B)
    (hv : ∀ p, v p ≠ 0 → ‖p‖ ≤ B)
    (hdisjoint : ∀ p, u p = 0 ∨ v p = 0) :
    mixedStress (periodizeVector L u) (periodizeVector L v) = fun _ _ => 0 := by
  funext e
  change (fun p => LensRotation.mixedEntry e (periodizeVector L u p)
    (periodizeVector L v p)) = _
  rw [← periodize_mixedEntry hL hsmall e hu hv]
  have hz : (fun p => LensRotation.mixedEntry e (u p) (v p)) = fun _ => 0 := by
    funext p
    rcases hdisjoint p with hp | hp <;> cases e <;> simp [LensRotation.mixedEntry,hp]
  rw [hz,periodize_zero]

/-- Vanishing mixed stress gives vanishing projected convection for actual
smooth solenoidal fields, before making any support assumptions. -/
theorem projectedMixed_eq_zero_of_stress (m : ℕ) (u v : SmoothField)
    (hu : u ∈ solenoidalFields) (hv : v ∈ solenoidalFields)
    (hstress : mixedStress u v = fun _ _ => 0) :
    projectedMixed m u v (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  have hm : physicalMixed u v = fun _ => 0 := by
    funext p
    rw [physicalMixed,← mixedStress_divergence_of_solenoidal
      ((smooth u).differentiable (by simp) p)
      ((smooth v).differentiable (by simp) p) (hu p) (hv p),hstress]
    simp [stressDivergence,directional]
  unfold projectedMixed
  rw [planarSobolev_congr m _ (fun _ => 0) _ contDiff_const _ (fun _ _ => rfl) hm]
  change TorusSobolev.projection (m : ℝ) (realize m 0) = 0
  rw [(realize m).map_zero,map_zero]

theorem large_support_centered {s : ℝ} (hs : 0 < s) (c p : Plane)
    (hp : RadialCutoffs.largeV false s c.1 c.2 p ≠ 0) : ‖p-c‖ ≤ 5*s := by
  rw [PeriodicCutoffs.largeV_eq_translate] at hp
  exact PeriodicCutoffs.largeV_centered_support_norm false hs (p-c) hp

set_option maxHeartbeats 1600000 in
/-- A composite of two disjoint radial vortices is stationary after
periodization. The hypotheses distinguish separation of the two supports
from the bound that prevents intersections between periodic copies. -/
theorem composite_stationary_of_separated (m : ℕ) {s R B : ℝ}
    (hs : 0 < s) (hR : 0 < R) (c d : Plane)
    (hperiod : 2*B < 1) (hlarge : 10*s < 1) (hseed : 2*R < 1)
    (hc : 5*s+‖c‖ ≤ B) (hd : R+‖d‖ ≤ B)
    (_hcc : 10*s < ‖c-(-c)‖)
    (hcd : 5*s+R < ‖c-d‖) (_hnd : 5*s+R < ‖(-c)-d‖) :
    selfConvection m (composite hs hR c d) (smooth _) (periodic _) = 0 := by
  have hub : ∀ p, RadialCutoffs.largeV false s c.1 c.2 p ≠ 0 → ‖p‖ ≤ B := by
    intro p hp
    have h := large_compact_support hs c hc (subset_tsupport _ hp)
    simpa only [Metric.mem_closedBall,dist_zero_right] using h
  have hwb : ∀ p, translate d (Cutoff.smallW R) p ≠ 0 → ‖p‖ ≤ B := by
    intro p hp
    have h := seed_compact_support hR d hd (subset_tsupport _ hp)
    simpa only [Metric.mem_closedBall,dist_zero_right] using h
  have hw : ∀ p, translate d (Cutoff.smallW R) p ≠ 0 → ‖p-d‖ ≤ R :=
    fun p hp => smallW_support_norm hR (p-d) hp
  have huw : ∀ p, RadialCutoffs.largeV false s c.1 c.2 p = 0 ∨
      translate d (Cutoff.smallW R) p = 0 :=
    disjoint_of_separated (large_support_centered hs c) hw hcd
  have huw' : projectedMixed m (large hs c) (centeredField hR d)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 :=
    projectedMixed_eq_zero_of_stress m _ _ (large_solenoidal hs c)
      (centeredVortex_divergence zero_lt_one hR d)
      (mixedStress_periodize_eq_zero zero_lt_one hperiod hub hwb huw)
  have h := selfConvection_add m (large hs c) (centeredField hR d)
    (smooth _) (smooth _) (periodic _) (periodic _)
  have hU : selfConvection m (large hs c) (smooth _) (periodic _) = 0 :=
    PeriodicCutoffs.selfConvection_periodicLarge_eq_zero false m hs hlarge c
  rw [huw', hU,
    centeredField_stationary m hR hseed d,add_zero,add_zero] at h
  exact h

/-- Each summand A and F separately solves the stationary projected Euler
equation. Their sum travels on the periodic Euler orbit. -/
theorem profile_stationary (m : ℕ) {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (i : Fin 2) :
    selfConvection m (profile ha i) (smooth _) (periodic _) = 0 := by
  fin_cases i
  · exact PeriodicCutoffs.selfConvection_periodicLarge_eq_zero true m
      (show 0 < a/2 by positivity) (by linarith) 0
  · apply composite_stationary_of_separated m (B := 2*a)
      (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity)
      (anchor a) (seedCenter a)
    · linarith
    · linarith
    · linarith
    · rw [anchor_norm ha]; linarith
    · linarith [seedCenter_norm_le ha]
    · have h := norm_fst_le (anchor a - (-anchor a))
      change |a-(-a)| ≤ ‖anchor a - (-anchor a)‖ at h
      rw [abs_of_pos (by linarith : 0 < a-(-a))] at h
      linarith
    · have h := norm_fst_le (anchor a - seedCenter a)
      change |a-a/2| ≤ ‖anchor a - seedCenter a‖ at h
      rw [abs_of_pos (by linarith : 0 < a-a/2)] at h
      linarith
    · have h := norm_fst_le ((-anchor a) - seedCenter a)
      change |-a-a/2| ≤ ‖(-anchor a) - seedCenter a‖ at h
      rw [abs_of_neg (by linarith : -a-a/2 < 0)] at h
      linarith

end ControlFoundations.Stationarity
