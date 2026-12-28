module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughEnergySpace
public import FlowAnalysis.PeriodEnergyBalance

@[expose] public section

/-!
# Bochner energy regularity on the genuine period-L torus

Every native positive-viscosity rough trajectory belongs to L2 in time with
values in the actual period-L H1 space. The result is transported by the
proved bounded normalization and rescaling operators, so it applies to every
native trajectory rather than only a selected family of constructed ones.
-/

noncomputable section

namespace FlowAnalysis.PeriodEnergySpace

open Set MeasureTheory PeriodGeometry PeriodRealSobolev TorusSobolev
open PeriodWeakTimeIntegral
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- The native H1 representative is the bounded rescaling of its normalized
actual unit-torus H1 representative. -/
theorem realize_one_normalized {L : ℝ} (hL : 0 < L) (u : Field L) :
    realize hL ((1 : ℕ) : ℝ) u =
      PeriodRealSobolev.rescale hL ((1 : ℕ) : ℝ)
        (RealSmoothSobolev.realize 1 ((PeriodGeometry.rescale hL).symm u)) := by
  rw [← RealOrderPhysicalTrajectories.realizeReal_nat 1,
    ← realize_rescale, (PeriodGeometry.rescale hL).apply_symm_apply]

section Trajectory

variable {L : ℝ} {hL : 0 < L} {r ν T : ℝ} {E : Submodule ℝ (Field L)}
  {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
  (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y)

@[simp] theorem smoothState_normalize (t : ℝ) :
    (normalizedTrajectory hL w).smoothState t =
      (PeriodGeometry.rescale hL).symm (w.smoothState t) := rfl

/-- Strong measurability in the actual native H1 norm, without any assumed
H1 temporal regularity of the rough solution. -/
theorem h1_aestronglyMeasurable :
    AEStronglyMeasurable (fun t => realize hL ((1 : ℕ) : ℝ) (w.smoothState t))
      (volume.restrict (Icc 0 T)) := by
  have h := (PeriodRealSobolev.rescale hL ((1 : ℕ) : ℝ)).continuous.comp_aestronglyMeasurable
    (RoughEnergySpace.h1_aestronglyMeasurable (normalizedTrajectory hL w))
  simpa only [Function.comp_def, smoothState_normalize, ← realize_one_normalized] using h

/-- Actual Bochner L2([0,T];H1) regularity on the period-L quotient torus.
The H1 norm is the established coordinate norm, proved equivalent to the
ordinary-volume physical Fourier H1 norm. -/
theorem h1_memLp (hν : 0 < ν) :
    MemLp (fun t => realize hL ((1 : ℕ) : ℝ) (w.smoothState t)) 2
      (volume.restrict (Icc 0 T)) := by
  have h := (PeriodRealSobolev.rescale hL ((1 : ℕ) : ℝ)).comp_memLp'
    (RoughEnergySpace.h1_memLp (normalizedTrajectory hL w)
      (div_pos hν (sq_pos_of_pos hL)))
  simpa only [Function.comp_def, smoothState_normalize, ← realize_one_normalized] using h

theorem h1_norm_sq_integrable (hν : 0 < ν) :
    Integrable (fun t => ‖realize hL ((1 : ℕ) : ℝ) (w.smoothState t)‖ ^ 2)
      (volume.restrict (Icc 0 T)) :=
  (memLp_two_iff_integrable_sq_norm (h1_aestronglyMeasurable w)).mp (h1_memLp w hν)

end Trajectory

end FlowAnalysis.PeriodEnergySpace
