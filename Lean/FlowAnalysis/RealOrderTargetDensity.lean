module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevDensity
public import FlowAnalysis.RealOrderPhysicalTrajectories
public import FlowAnalysis.PhysicalControlMomentum
public import FlowAnalysis.WeakSolenoidalCharacterization

@[expose] public section

/-!
# Exact-mean smooth target approximation at every real Sobolev order

The symmetric Fourier cutoffs already converge in every real weighted
Sobolev norm. Their one actual smooth physical representative is therefore
an approximant in the real-order realization as well. Reality, pointwise
solenoidality and the exact genuine spatial mean are all retained.

In particular, a rough real weakly solenoidal target with the same actual
mean as a smooth initial field can be approximated by smooth physical
targets on exactly that mean leaf. No flow or solution theory is used.
-/

noncomputable section

namespace FlowAnalysis.RealOrderTargetDensity

open Set Filter RealSmoothSobolev TorusSobolev TorusFourier TorusReal
open TorusWeakDivergence RealSobolevDensity RealOrderPhysicalTrajectories
open WeakSolenoidalCharacterization PhysicalControlMomentum
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- The physical cutoff realizes exactly the same L2 class at a fractional
order; only its weighted-norm certificate depends on that order. -/
theorem realizeReal_smoothApproximation (r : ℝ) (S : Finset FourierLeray.Frequency)
    (u : TorusL2) (hu : IsReal u) :
    realizeReal r (smoothApproximation S u) = truncate r (symmetricSet S) u := by
  apply Subtype.ext
  rw [realizeReal_underlying]
  have h := congrArg (fun v : Sobolev ((0 : ℕ) : ℝ) => v.val)
    (realize_smoothApproximation 0 S u hu)
  change (realize 0 (smoothApproximation S u)).val = truncateL2 (symmetricSet S) u at h
  rw [PhysicalSobolevLowering.realize_underlying] at h
  exact h

theorem smoothApproximation_tendsto_real (r : ℝ) (u : Sobolev r)
    (hu : IsReal u.val) :
    Tendsto (fun S => realizeReal r (smoothApproximation S u.val)) atTop (𝓝 u) := by
  simpa only [realizeReal_smoothApproximation r _ _ hu, Function.comp_def] using
    (truncate_tendsto r u).comp symmetricSet_tendsto

/-- Arbitrary real weakly solenoidal Sobolev targets admit smooth pointwise
solenoidal approximants with exactly the same actual Haar mean. -/
theorem exists_smooth_approximation (r : ℝ) (u : Sobolev r)
    (hr : IsReal u.val) (hd : IsWeaklySolenoidal u.val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) ∧
      mean (realizeReal r v).val = mean u.val ∧ ‖u - realizeReal r v‖ < ε := by
  have hP : leray u.val = u.val := (isWeaklySolenoidal_iff_leray_eq_self _).mp hd
  obtain ⟨S, hS⟩ := ((Metric.tendsto_nhds.mp
    (smoothApproximation_tendsto_real r u hr)) ε hε).exists
  refine ⟨smoothApproximation S u.val, smoothApproximation_divergence S u.val hr hP,
    ?_, ?_⟩
  · rw [realizeReal_smoothApproximation r S u.val hr]
    exact symmetric_truncate_mean S u.val
  · simpa only [dist_eq_norm, norm_sub_rev] using hS

/-- Equality with the mean of a smooth initial field becomes equality of
the two actual planar means required by the seven-profile control theorem. -/
theorem exists_smooth_same_mean_approximation (r : ℝ) (u : Sobolev r)
    (hr : IsReal u.val) (hd : IsWeaklySolenoidal u.val) (v₀ : SmoothField)
    (hmean : mean u.val = mean (realizeReal r v₀).val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, (∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0) ∧
      PhysicalMean.physicalMean (v : Plane → Plane) =
        PhysicalMean.physicalMean (v₀ : Plane → Plane) ∧
      ‖u - realizeReal r v‖ < ε := by
  obtain ⟨v, hv, hmv, hclose⟩ := exists_smooth_approximation r u hr hd ε hε
  refine ⟨v, hv, ?_, hclose⟩
  apply physicalMean_eq_of_momentum_eq 0
  simpa only [momentum_apply, realizeReal_underlying,
    PhysicalSobolevLowering.realize_underlying] using hmv.trans hmean

end FlowAnalysis.RealOrderTargetDensity
