module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Terminal
public import Planar.Approximation.Torus
public import Planar.ContinuousControls.Embedded

/-! # Theorem 4.2 on the torus from the fixed-data fluctuation test

Use the same prescribed mean and force on [0,T] throughout (3.5).
The order-one approximation gives the compact comparison families for
all final orders, including zero. Apply the periodic Proposition 3.3.
-/
@[expose] public noncomputable section
namespace Planar.FixedMean
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalActuatorCoefficients (physicalSpan)
open PhysicalObservations (representativeField realization)
open Approximation.Periodic (K M Hypothesis)
open TorusCriterion (lowerStrong lower_strong_realization spanFamily)
open FourierControl (LocallySaturating)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1050000

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}
  {ν T : ℝ} {m : ℕ} {x : L2} {f : ℝ → L2}

theorem Data.hypothesis {G : ι → C(Torus,Registry.Plane)} (D : Data G ν T f)
    (ha : D.available x = zeroPhase) (hx : Velocity x) (hm : 1 ≤ m) :
    Hypothesis G m ν T x f := by
  intro b hb γ hγ B hB
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.1
  let j := (ForcedSpace.direction 1).comp ((lowerStrong hm).comp (K m))
  let z : C(B,Phase) := ⟨fun p => meanPath x f b + j p.val,
    continuous_const.add (j.continuous.comp continuous_subtype_val)⟩
  have hz (p : B) : average (z p) = M x f b := by
    have hj : average (j p.val) = 0 := (erase_eq_self_iff _).mp (erase_direction _)
    change average (meanPath x f b + j p.val) = _
    rw [average.map_add,average_meanPath,hj,add_zero]
  let R : Phase →L[ℝ] L2 := (realization 1).comp (ForcedEvolution.phase 1).subtypeL
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp R.uniformContinuous
    (γ/period) (div_pos hγ period_pos)
  obtain ⟨a,hab,α,hα,_,y,_,hy,he⟩ := D.terminal hx ha ⟨hb.1,hb.2.le⟩ z hz hδ
  refine ⟨a,hab,α,hα,fun p => ?_⟩
  obtain ⟨v,hv,hve⟩ := hy p
  refine ⟨v,hv,?_⟩
  have h := hclose ((ContinuousMap.dist_lt_iff hδ).mp he p)
  change dist (realization 1 (y p).val)
    (realization 1 ((meanPath x f b).val + (lowerStrong hm (K m p.val)).val)) < _ at h
  rw [dist_eq_norm,(realization 1).map_add,meanPath_physical,lower_strong_realization,
    ← sub_sub] at h
  rw [hve,ordinaryL2Norm,mul_comm]
  exact (lt_div_iff₀ period_pos).mp h

/-- The physical test alone suffices for (3.5), independently of how
availability has been obtained. -/
theorem Data.hypothesis_of_physical {G : ι → C(Torus,Registry.Plane)} (D : Data G ν T f)
    (hx : Velocity x) (hm : 1 ≤ m)
    (h : ∀ z : Linearised.Periodic.H1.State, ∀ (P : Type) [MetricSpace P] [CompactSpace P]
      (a : C(P,ℝ)), PhysicalTest G ν T x f (a • ContinuousMap.const P z)) :
    Hypothesis G m ν T x f := by
  apply D.hypothesis _ hx hm
  refine le_antisymm (fun _ hu => hu.1) ?_
  intro u hu
  have H := (D.available_physical_iff x (coordinates ⟨u,hu⟩)).mpr (h _)
  change (coordinates.symm (coordinates ⟨u,hu⟩)).val ∈ D.available x at H
  rwa [coordinates.symm_apply_apply] at H

/-- All physical fluctuation directions satisfy the availability condition under local saturation. -/
theorem physical_availability (A : Data (fun i => representativeField (g i)) ν T f)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g)) (x : L2) (z : Linearised.Periodic.H1.State)
    (P : Type) [MetricSpace P] [CompactSpace P] (a : C(P,ℝ)) :
    PhysicalTest (fun i => representativeField (g i)) ν T x f (a • ContinuousMap.const P z) := by
  apply (A.available_physical_iff x z).mp _ P a
  rw [A.available_eq x hg hz hs]
  exact (coordinates.symm z).property

theorem periodic_control_of_saturation (g : ι → SmoothField) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g)) :
    FiniteControls.Controls (fun i => representativeField (g i)) := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv L
  let A : Data (fun i => representativeField (g i)) ν T f :=
    ⟨hν,hT,FiniteControls.energy_data hf,hr,fun i => FiniteControls.mean_representative (hz i)⟩
  have hu := A.hypothesis_of_physical hx (le_max_left 1 r) (physical_availability A hg hz hs x)
  exact Approximation.Periodic.proposition_3_3 hν hT hx hf hr A.zero hu v hv L hε

theorem theorem_2_3_embedded {z : Registry.Plane} {a : ℝ} (ha : 0 < a)
    (ho : TorusCriterion.Flat (Interior.Shifts.disk z (3*a))) :
    Periodic.AllOrders (ScalarForcing.field z ha) := by
  have hz : physicalMean (ScalarForcing.repeated z ha 0) = 0 :=
    Localized.pair_span_mean z ha _ ((physicalSpan (Localized.pair z ha)).add_mem
      (Submodule.subset_span (mem_range_self 0)) (Submodule.subset_span (mem_range_self 1)))
  exact Dependency.scalar_control (periodic_control_of_saturation _
    (fun _ => ScalarForcing.repeated_solenoidal z ha 0)
    (fun _ => hz) (ContinuousControls.embedded_saturation ha ho))

/-- Theorem 2.3 via the periodic two-disk criterion, the fixed-data Euler return, the
physical fluctuation test, Theorem 4.2 on the torus and Proposition 3.3. -/
theorem theorem_2_3 {region : Set Registry.Torus} (hregion : IsOpen region)
    (hne : region.Nonempty) : Periodic.Target region := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' region) := hregion.preimage σ.continuous
  have hn : (σ ⁻¹' region).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p,by simpa only [mem_preimage,σ.apply_symm_apply] using hp⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  have hz : physicalMean (ScalarForcing.repeated z ha 0) = 0 :=
    Localized.pair_span_mean z ha _ ((physicalSpan (Localized.pair z ha)).add_mem
      (Submodule.subset_span (mem_range_self 0)) (Submodule.subset_span (mem_range_self 1)))
  refine ⟨ScalarForcing.field z ha,ScalarForcing.profile z ha hs hl,Dependency.scalar_control ?_⟩
  exact periodic_control_of_saturation _ (fun _ => ScalarForcing.repeated_solenoidal z ha 0)
    (fun _ => hz) (Dependency.periodic_profile_saturation z ha hs)

end Planar.FixedMean
