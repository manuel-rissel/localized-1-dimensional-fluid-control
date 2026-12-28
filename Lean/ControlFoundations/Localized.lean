module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.CircularReduction
public import ControlFoundations.LocalizedDimension
public import FlowAnalysis.TranslatedControllability

/-! # Localization and translation of the two summands of the profile -/

@[expose] public section
noncomputable section
namespace ControlFoundations.Localized

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open LocalTorusForcing TorusFourier PhysicalActuatorCoefficients
open PhysicalControlReachability PhysicalTranslation

abbrev Plane := ℝ × ℝ

def pair (z : Plane) {a : ℝ} (ha : 0 < a) : Fin 2 → SmoothField :=
  fun i => PhysicalTranslation.translate z (Profiles.profile ha i)

theorem pair_span (z : Plane) {a : ℝ} (ha : 0 < a) :
    physicalSpan (pair z ha) = PhysicalTranslatedControl.space z (Profiles.controlSpace ha) :=
  (PhysicalTranslatedControl.space_span z (Profiles.profile ha)).symm

theorem pair_divergence (z : Plane) {a : ℝ} (ha : 0 < a) (i : Fin 2) (p : Plane) :
    divergence (pair z ha i : Plane → Plane) p = 0 := by
  rw [pair, PhysicalTranslation.translate_divergence]
  exact Profiles.profile_solenoidal ha i _

theorem pair_mean (z : Plane) {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    PhysicalMean.physicalMean (pair z ha i : Plane → Plane) = 0 := by
  rw [pair, PhysicalTranslation.translate_mean]
  exact Profiles.profile_mean_zero ha i

theorem pair_outside (z : Plane) {a : ℝ} (ha : 0 < a) (i : Fin 2) (p : Plane)
    (hp : toTorus p ∉ ControlRegionGeometry.localizationSet z a) :
    (pair z ha i : Plane → Plane) p = 0 := by
  apply Profiles.profile_zero_outside ha i (p-z)
  intro h
  apply hp
  apply (ControlRegionGeometry.mem_localizationSet_iff z a p).mpr
  exact Set.image_mono (Metric.closedBall_subset_closedBall (show 3*a ≤ 6*a by linarith)) h

theorem pair_quotient_tsupport (z : Plane) {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    tsupport (PhysicalMean.quotient (pair z ha i) (smooth _) (periodic _)) ⊆
      ControlRegionGeometry.localizationSet z a := by
  apply closure_minimal _ (ControlRegionGeometry.localizationSet_closed z a)
  intro q hq
  by_contra hn
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  exact hq (pair_outside z ha i p hn)

theorem pair_span_outside (z : Plane) {a : ℝ} (ha : 0 < a)
    (f : SmoothField) (hf : f ∈ physicalSpan (pair z ha))
    (p : Plane) (hp : toTorus p ∉ ControlRegionGeometry.localizationSet z a) :
    (f : Plane → Plane) p = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact pair_outside z ha i p hp
  | zero => rfl
  | add u v _ _ hu hv =>
    change (u : Plane → Plane) p + (v : Plane → Plane) p = 0
    rw [hu, hv, add_zero]
  | smul c u _ hu =>
    change c • (u : Plane → Plane) p = 0
    rw [hu, smul_zero]

theorem pair_span_mean (z : Plane) {a : ℝ} (ha : 0 < a)
    (f : SmoothField) (hf : f ∈ physicalSpan (pair z ha)) :
    PhysicalMean.physicalMean (f : Plane → Plane) = 0 := by
  apply (PhysicalControlMomentum.momentum_realize_zero_iff 0 f).mp
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact (PhysicalControlMomentum.momentum_realize_zero_iff 0 _).mpr (pair_mean z ha i)
  | zero => rw [map_zero, map_zero]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, map_smul, hu, smul_zero]

end ControlFoundations.Localized
