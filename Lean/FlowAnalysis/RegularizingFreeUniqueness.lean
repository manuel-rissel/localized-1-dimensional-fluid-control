module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughTrajectoryUniqueness

@[expose] public section

/-!
# Choice independence of standard rough-data regularizing free curves

The existing standard free-curve interface imposes its actual equation at
every positive Sobolev order. It therefore meets the hypotheses of the
proved rough-start uniqueness theorem with no additional assumptions.
-/

noncomputable section

namespace FlowAnalysis.RegularizingFreeUniqueness

open Set MeasureTheory RealSmoothSobolev TorusSobolev
open RoughPhysicalTrajectories RealOrderPhysicalTrajectories

attribute [local irreducible] TorusSobolev.HasOrder

/-- Restriction of an existing actual free curve to a finite time interval;
the state is extended constantly to negative times exactly as before. -/
def trajectory {ν : ℝ} {x : Sobolev ((0 : ℕ) : ℝ)}
    (D : RegularizingFreeCurve ν x) (T : ℝ) (hT : 0 < T) :
    Trajectory ((1 : ℕ) : ℝ) ν ⊥ T x (realizeReal ((1 : ℕ) : ℝ) (D.smoothState T)) where
  order_nonneg := by norm_num
  duration_pos := hT
  state := D.extension
  state_continuous := D.extension_continuous
  smoothState := D.smoothState
  state_matches := by
    intro t ht
    rw [D.extension_eq ht.le]
    exact D.smooth_matches t ht
  force := fun _ => 0
  switches := ∅
  force_measurable := stronglyMeasurable_const
  force_continuous := fun _ _ => continuousAt_const
  force_bounded := ⟨0, le_rfl, fun _ => by simp only [map_zero, norm_zero, le_refl]⟩
  force_mem := fun _ => Submodule.zero_mem _
  state_divergence := D.divergence
  equation := fun _ ht _ => D.equation_real ((1 : ℕ) : ℝ) ht.1
  initial := D.extension_zero
  terminal := rfl

/-- The standard regularizing free velocity is uniquely determined by its
arbitrary L2 initial value and positive viscosity. -/
theorem state_unique {ν : ℝ} (hν : 0 < ν) {x : Sobolev ((0 : ℕ) : ℝ)}
    (D F : RegularizingFreeCurve ν x) {t : ℝ} (ht : 0 ≤ t) :
    D.state t = F.state t := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let w := trajectory D T hT
  let v := trajectory F T hT
  have hstart : w.state 0 = v.state 0 := by
    change D.extension 0 = F.extension 0
    rw [D.extension_zero, F.extension_zero]
  have h := RoughTrajectoryUniqueness.state_eq_on_interval w v hν (by norm_num)
    (fun _ _ _ => rfl) hstart t ⟨ht, by dsimp [T]; linarith⟩
  change D.extension t = F.extension t at h
  rwa [D.extension_eq ht, F.extension_eq ht] at h

/-- The physical smooth positive-time representatives themselves agree,
using injectivity of their genuine Fourier Sobolev realization. -/
theorem smoothState_unique {ν : ℝ} (hν : 0 < ν) {x : Sobolev ((0 : ℕ) : ℝ)}
    (D F : RegularizingFreeCurve ν x) {t : ℝ} (ht : 0 < t) :
    D.smoothState t = F.smoothState t := by
  apply realize_injective 0
  rw [D.smooth_matches t ht, F.smooth_matches t ht]
  exact state_unique hν D F ht.le

end FlowAnalysis.RegularizingFreeUniqueness
