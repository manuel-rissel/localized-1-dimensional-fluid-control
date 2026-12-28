module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ActuatorLocalization
public import FlowAnalysis.PuncturedTorus
public import FlowAnalysis.TorusConvolution

@[expose] public section

/-!
# Placing a fixed translated actuator family inside any open control region

The support set is the image of an actual closed ball in the plane's
existing product norm. Its center and radius are selected from an arbitrary
nonempty open quotient-torus region. These choices precede all PDE data.
Translation of this set is identified using the actual quotient map.
-/

noncomputable section

namespace FlowAnalysis.ControlRegionGeometry

open Set LocalTorusForcing TorusFourier

abbrev Plane := ℝ × ℝ

def localizationSet (z : Plane) (a : ℝ) : Set Torus :=
  toTorus '' Metric.closedBall z (6 * a)

theorem localizationSet_compact (z : Plane) (a : ℝ) :
    IsCompact (localizationSet z a) :=
  (isCompact_closedBall z (6 * a)).image toTorus_continuous

theorem localizationSet_closed (z : Plane) (a : ℝ) :
    IsClosed (localizationSet z a) := (localizationSet_compact z a).isClosed

/-- Membership in the translated physical support set is exactly
membership of the translated-back point in the original support set. -/
theorem mem_localizationSet_iff (z : Plane) (a : ℝ) (p : Plane) :
    toTorus p ∈ localizationSet z a ↔
      toTorus (p - z) ∈ ActuatorLocalization.localizationSet a := by
  constructor
  · rintro ⟨q, hq, heq⟩
    refine ⟨q - z, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hq
    · rw [TorusConvolution.toTorus_sub, heq, ← TorusConvolution.toTorus_sub]
  · rintro ⟨q, hq, heq⟩
    refine ⟨q + z, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hq
    · have h : toTorus (q + z - z) = toTorus (p - z) := by
        simpa only [add_sub_cancel_right] using heq
      rw [TorusConvolution.toTorus_sub, TorusConvolution.toTorus_sub] at h
      simpa only [sub_add_cancel] using congrArg (fun q : Torus => q + toTorus z) h

/-- Every nonempty open torus region contains one admissible translated
closed actuator support ball. The actual geometric inclusion is proved;
a numerical smallness inequality is not substituted for localization. -/
theorem exists_localized_scale {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ z : Plane, ∃ a : ℝ, 0 < a ∧ 10 * a < 1 ∧ localizationSet z a ⊆ ω := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨z, rfl⟩ := toTorus_surjective q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hω.preimage toTorus_continuous) z hq
  let a := min (r / 12) (1 / 20 : ℝ)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have har : a ≤ r / 12 := min_le_left _ _
  have haone : a ≤ 1 / 20 := min_le_right _ _
  refine ⟨z, a, ha, by linarith, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  apply hball
  have hdist : dist p z ≤ 6 * a := hp
  change dist p z < r
  linarith

end FlowAnalysis.ControlRegionGeometry
