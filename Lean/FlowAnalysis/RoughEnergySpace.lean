module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughEnergyBalance
public import FlowAnalysis.SobolevProductEstimates
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-!
# Bochner energy-space membership of every rough physical trajectory

The positive-time H1 representative is strongly measurable because its actual
L2 representative is measurable and the inclusion from the complete separable
H1 space into L2 is a continuous injection. The physical first-derivative
energy controls its H1 norm. The already derived energy balance consequently
places the very same velocity in L2 in time with values in H1, including the
rough initial endpoint and all finite control switches.
-/

noncomputable section

namespace FlowAnalysis.RoughEnergySpace

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open TorusSmooth SobolevLens PhysicalEnergy RoughEnergyBalance SmoothSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
local instance : SecondCountableTopology ScalarL2 := inferInstance
local instance : SecondCountableTopology TorusL2 :=
  PiLp.secondCountableTopology (p := 2) (β := fun _ : Fin 2 => ScalarL2)

/-- The actual Fourier Sobolev space is separable in its stronger norm. -/
theorem sobolev_secondCountable (s : ℝ) : SecondCountableTopology (Sobolev s) := by
  let : SecondCountableTopology FourierLeray.FourierL2 :=
    fourier.symm.isometry.isEmbedding.secondCountableTopology
  exact (weightedIsometry s).isometry.isEmbedding.secondCountableTopology

/-- Strong measurability of actual L2 representatives lifts to every
nonnegative Sobolev order whenever each value belongs to that space. -/
theorem stronglyMeasurable_of_underlying {α : Type*} [MeasurableSpace α]
    (s : ℝ) (hs : 0 ≤ s) (f : α → Sobolev s)
    (hf : StronglyMeasurable (fun a => (f a).val)) : StronglyMeasurable f := by
  let : SecondCountableTopology (Sobolev s) := sobolev_secondCountable s
  let : CompleteSpace (Sobolev s) := completeSpace_of_nonneg hs
  let : MeasurableSpace (Sobolev s) := borel (Sobolev s)
  let : BorelSpace (Sobolev s) := ⟨rfl⟩
  let : MeasurableSpace TorusL2 := borel TorusL2
  let : BorelSpace TorusL2 := ⟨rfl⟩
  let : T0Space TorusL2 := MetricSpace.instT0Space
  let : RegularSpace TorusL2 := UniformSpace.to_regularSpace
  let : T2Space TorusL2 := (R1Space.t2Space_iff_t0Space).mpr inferInstance
  have hinj : Function.Injective (inclusion s hs) := fun _ _ h => Subtype.ext h
  have he := (inclusion s hs).continuous.measurableEmbedding hinj
  have hm : Measurable ((inclusion s hs) ∘ f) := hf.measurable
  exact (he.measurable_comp_iff.mp hm).stronglyMeasurable

section Trajectory

variable {r ν T : ℝ} {E : Submodule ℝ SmoothField}
  {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)

/-- A harmless zero extension where the rough initial value need not lie
in H1. At every positive time this is the original physical representative. -/
def h1State (t : ℝ) : Sobolev ((1 : ℕ) : ℝ) :=
  if 0 < t then realize 1 (w.smoothState t) else 0

@[simp] theorem h1State_of_pos {t : ℝ} (ht : 0 < t) :
    h1State w t = realize 1 (w.smoothState t) := ite_eq_left ht

theorem h1State_underlying (t : ℝ) :
    (h1State w t).val = if 0 < t then (w.state t).val else (0 : TorusL2) := by
  by_cases ht : 0 < t
  · rw [h1State_of_pos w ht, ite_eq_left ht]
    rw [PhysicalSobolevLowering.realize_underlying]
    have he : (realize 0 (w.smoothState t)).val = (w.state t).val :=
      congrArg (fun z : Sobolev ((0 : ℕ) : ℝ) => z.val) (w.state_matches t ht)
    rw [PhysicalSobolevLowering.realize_underlying] at he
    exact he
  · simp only [h1State, ite_eq_right ht]
    rfl

theorem h1State_stronglyMeasurable : StronglyMeasurable (h1State w) := by
  let : SecondCountableTopologyEither ℝ TorusL2 := ⟨Or.inl inferInstance⟩
  have hc : Continuous (fun t => (w.state t).val) :=
    (inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp w.state_continuous
  have hm : StronglyMeasurable (fun t => if 0 < t then (w.state t).val else (0 : TorusL2)) :=
    hc.stronglyMeasurable.ite measurableSet_Ioi stronglyMeasurable_const
  have he : (fun t => (h1State w t).val) =
      (fun t => if 0 < t then (w.state t).val else (0 : TorusL2)) :=
    funext (h1State_underlying w)
  exact stronglyMeasurable_of_underlying ((1 : ℕ) : ℝ) (by norm_num) (h1State w)
    (he.symm ▸ hm)

/-- The original positive-time physical H1 field is almost everywhere
strongly measurable on the full closed control interval. -/
theorem h1_aestronglyMeasurable :
    AEStronglyMeasurable (fun t => realize 1 (w.smoothState t))
      (volume.restrict (Icc 0 T)) := by
  apply (h1State_stronglyMeasurable w).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Set.countable_singleton (0 : ℝ)).ae_notMem (volume.restrict (Icc 0 T))] with t ht hn
  exact h1State_of_pos w (lt_of_le_of_ne ht.1 (Ne.symm (by simpa only [mem_singleton_iff] using hn)))

/-- First physical derivative energy controls the actual Fourier H1 norm;
all quantities refer to the same positive-time spatial field. -/
theorem h1_norm_sq_le {t : ℝ} (ht : 0 < t) :
    ‖realize 1 (w.smoothState t)‖ ^ 2 ≤
      3 * (energy w t + dissipation w t) := by
  have h := SobolevProductEstimates.norm_sq_le_three_derivatives 1
    (ofPeriodicPlanar (w.smoothState t) (smooth _) (periodic _))
  simp only [pow_one, List.replicate_succ, List.replicate_zero] at h
  change ‖ofSmoothVector 1 (ofPeriodicPlanar (w.smoothState t) (smooth _) (periodic _))‖ ^ 2 ≤ _
  rw [energy, ← w.state_matches t ht]
  simpa only [dissipation, coordinateL2, PhysicalSobolevLowering.realize_underlying, add_assoc] using h

/-- The real H1 squared norm is integrable in time, with no H1 continuity
or gradient-integrability premise imposed on the input trajectory. -/
theorem h1_norm_sq_integrable (hν : 0 < ν) :
    Integrable (fun t => ‖realize 1 (w.smoothState t)‖ ^ 2)
      (volume.restrict (Icc 0 T)) := by
  have hbound := ((energy_integrableOn w).add (dissipation_integrableOn w hν)).const_mul 3
  apply hbound.mono' ((h1_aestronglyMeasurable w).norm.pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Set.countable_singleton (0 : ℝ)).ae_notMem (volume.restrict (Icc 0 T))] with t ht hn
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact h1_norm_sq_le w (lt_of_le_of_ne ht.1 (Ne.symm (by simpa only [mem_singleton_iff] using hn)))

/-- Every existing positive-viscosity rough controlled witness belongs to
L2([0,T];H1), for its actual physical representative. -/
theorem h1_memLp (hν : 0 < ν) :
    MemLp (fun t => realize 1 (w.smoothState t)) 2 (volume.restrict (Icc 0 T)) :=
  (memLp_two_iff_integrable_sq_norm (h1_aestronglyMeasurable w)).mpr
    (h1_norm_sq_integrable w hν)

end Trajectory

end FlowAnalysis.RoughEnergySpace
