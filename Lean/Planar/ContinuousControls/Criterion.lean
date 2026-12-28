module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Hypothesis
public import Planar.ContinuousControls.Jumps
public import Planar.Approximation.Torus
public import Planar.Dependency.Torus
public import Planar.Overlap.TorusSeed

/-! # Theorem 4.2 on the torus and Theorem 2.3 through periodic Proposition 3.3

The jump argument only needs the restriction of the prescribed force
to the interval before the switch. Proposition 3.3 then uses the full
force and gives the terminal Sobolev estimate and exact observations.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalActuatorCoefficients (physicalSpan)
open ControlFoundations.PhysicalObservations (representativeField)
open Planar.FourierControl (LocallySaturating)
open Planar.TorusCriterion (spanFamily)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}
  {m : ℕ} {ν T : ℝ} {x : L2} {f : ℝ → L2}

/-- Local saturation implies (3.5) for each vorticity order, with a
continuous family of smooth coefficients on each common switch window. -/
theorem hypothesis_of_saturation (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g))
    (hm : 1 ≤ m) (hν : 0 < ν) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    Approximation.Periodic.Hypothesis (fun i => representativeField (g i)) m ν T x f := by
  apply hypothesis_of_jumps hm hν hx hf hr
  intro b hb he
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) b ⊆ Icc 0 T from Icc_subset_Icc_right hb.2.le)
  have hf' : MemL2Hs 0 b f :=
    ⟨hf.1.mono_measure hμ,hf.2.1.filter_mono (ae_mono hμ),hf.2.2.mono_measure hμ⟩
  exact jumps hg hz hs hν hb.1
    (Periodic.order_one_approx hf' (hr.filter_mono (ae_mono hμ))) he

/-- Theorem 4.2 on the torus, using Proposition 3.3 at every terminal order. -/
theorem periodic_control_via_3_3 (g : ι → SmoothField) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g)) :
    FiniteControls.Controls (fun i => representativeField (g i)) := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv L
  have hu := hypothesis_of_saturation hg hz hs (le_max_left 1 r) hν hx
    (FiniteControls.energy_data hf) hr
  exact Approximation.Periodic.proposition_3_3 hν hT hx hf hr
    (fun i => FiniteControls.mean_representative (hz i)) hu v hv L hε

/-- Both proofs of local saturation use the same physical chart and the
same single real coefficient multiplying (2.1). -/
private theorem localized_target
    (hsat : ∀ (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a), 10*a < 1 →
      LocallySaturating (spanFamily (fun _ : Unit => ScalarForcing.repeated z ha 0)))
    {region : Set Registry.Torus} (hregion : IsOpen region) (hne : region.Nonempty) :
    Periodic.Target region := by
  let σ := PeriodGeometry.torusScale Registry.period_pos
  have hopen : IsOpen (σ ⁻¹' region) := hregion.preimage σ.continuous
  have hn : (σ ⁻¹' region).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p, by simpa only [mem_preimage,σ.apply_symm_apply] using hp⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  have hz : physicalMean (ScalarForcing.repeated z ha 0) = 0 :=
    Localized.pair_span_mean z ha _ ((physicalSpan (Localized.pair z ha)).add_mem
      (Submodule.subset_span (mem_range_self 0)) (Submodule.subset_span (mem_range_self 1)))
  refine ⟨ScalarForcing.field z ha,ScalarForcing.profile z ha hs hl,Dependency.scalar_control ?_⟩
  exact periodic_control_via_3_3 _ (fun _ => ScalarForcing.repeated_solenoidal z ha 0)
    (fun _ => hz) (hsat z ha hs)

/-- Theorem 2.3 by the two-disk criterion and Proposition 3.3. -/
theorem theorem_2_3_by_criteria_via_3_3 {region : Set Registry.Torus}
    (hregion : IsOpen region) (hne : region.Nonempty) : Periodic.Target region :=
  localized_target (fun z _ ha hs => Dependency.periodic_profile_saturation z ha hs) hregion hne

/-- Theorem 2.3 by the shrinking lens argument and Proposition 3.3. -/
theorem theorem_2_3_by_overlap_via_3_3 {region : Set Registry.Torus}
    (hregion : IsOpen region) (hne : region.Nonempty) : Periodic.Target region :=
  localized_target (fun z _ ha hs => Overlap.periodic_profile_saturation z ha hs) hregion hne

end Planar.ContinuousControls
