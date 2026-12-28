module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakMomentum
public import ControlFoundations.ForceProjection
public import FlowAnalysis.PhysicalForcedReference

/-!
# Energy solutions from smooth reference evolutions

Clamping the data outside the time interval lets a smooth reference enter
the rough trajectory interface. The solution depends only on the restrictions
of the force and state to that interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothReference

open Set MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev TorusSobolev PhysicalControlReachability
open PhysicalControlWords PhysicalForcedReference RealOrderPhysicalTrajectories

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ}

theorem congr_on (hT : 0 < T) {u₀ : L2} {f g u v : ℝ → L2}
    (hu : Solution ν T u₀ f u) (he : EqOn u v (Icc 0 T)) (hf : EqOn f g (Icc 0 T)) :
    Solution ν T u₀ g v := by
  have h0 := he (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
  have e : u =ᵐ[volume.restrict (Icc 0 T)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact he ht
  have d : (fun t => dissipation (u t)) =ᵐ[volume.restrict (Icc 0 T)] fun t => dissipation (v t) := by
    filter_upwards [e] with t ht
    rw [ht]
  have p : (fun t => pairing (f t) (u t)) =ᵐ[volume.restrict (Icc 0 T)] fun t => pairing (g t) (v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [he ht,hf ht]
  refine ⟨h0.symm.trans hu.initial,hu.continuous.congr he.symm,?_,?_,?_,
    hu.dissipation_integrable.congr d,hu.power_integrable.congr p,?_⟩
  · intro t ht
    rw [← he ht]
    exact hu.solenoidal t ht
  · obtain ⟨hm,hreg,hi⟩ := hu.energy_class
    refine ⟨hm.congr e,?_,hi.congr ?_⟩
    · filter_upwards [hreg,e] with t ht he'
      rwa [← he']
    · filter_upwards [e] with t ht
      rw [ht]
  · intro φ hφ hd
    have et : (fun t => testedRHS ν (u t) (f t) φ) =ᵐ[volume.restrict (Icc 0 T)]
        fun t => testedRHS ν (v t) (g t) φ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [he ht,hf ht]
    obtain ⟨hi,hm⟩ := hu.momentum φ hφ hd
    refine ⟨hi.congr et,fun t ht => ?_⟩
    rw [← he ht, ← h0, ← ForceProjection.integral_congr et ht]
    exact hm t ht
  · intro t ht
    rw [← he ht, ← ForceProjection.integral_congr d ht,← ForceProjection.integral_congr p ht]
    exact hu.balance t ht

def word (hT : 0 < T) (v : Reference ν T) :
    PhysicalControlWords.Trajectory 0 ν ⊤ T (realize 0 (v.state 0)) (realize 0 (v.state T)) :=
  ofArc { duration_nonneg := hT.le
          state := v.state
          force := field v.force
          state_continuous := v.state_continuousOn 0
          force_continuous := (field_contDiff v.force 0).continuous.continuousOn
          state_divergence := v.divergence
          force_mem := fun _ _ => Submodule.mem_top
          equation := fun t ht => v.hasDerivAt 0 t (Ioo_subset_Icc_self ht)
          initial := rfl
          terminal := rfl }

def rough (hT : 0 < T) (v : Reference ν T) :
    RoughPhysicalTrajectories.Trajectory ((0:ℕ):ℝ) ν ⊤ T (realize 0 (v.state 0)) (realize 0 (v.state T)) := by
  let w := word hT v
  refine { order_nonneg := Nat.cast_nonneg _
           duration_pos := hT
           state := fun t => realize 0 (w.state t)
           state_continuous := w.state_continuous
           smoothState := w.state
           state_matches := fun _ _ => rfl
           force := w.force
           switches := w.switches
           force_measurable := ?_
           force_continuous := ?_
           force_bounded := ?_
           force_mem := w.force_mem
           state_divergence := fun t _ => w.state_divergence t
           equation := ?_
           initial := w.initial
           terminal := ?_ }
  · simpa only [realizeReal_nat] using w.force_measurable
  · simpa only [realizeReal_nat] using w.force_continuous
  · simpa only [realizeReal_nat] using w.force_bounded
  · simpa only [realizeReal_nat,rhsReal_nat] using w.equation
  · simpa only [realizeReal_nat] using w.terminal

theorem solution (hν : 0 < ν) (hT : 0 < T) (v : Reference (ν / period ^ 2) T) :
    Registry.Solution ν T (physical (v.state 0))
      (fun t => physical (field v.force t)) (fun t => physical (v.state t)) := by
  let W := PeriodRoughTrajectories.trajectoryRescale period_pos (ν := ν) (rough hT v)
  have hs := WeakTest.solution W hν
  have h0 : (PeriodRealSobolev.rescale period_pos ((0:ℕ):ℝ) (realize 0 (v.state 0))).val =
      physical (v.state 0) := realization_realize 0 _
  rw [h0] at hs
  refine congr_on hT hs ?_ ?_
  · intro t ht
    change realization 0 (realize 0 (v.state (clamp T t))) = physical (v.state t)
    rw [clamp_eq ht, realization_realize]
  · intro t ht
    change physical (field v.force (clamp T t)) = physical (field v.force t)
    rw [clamp_eq ht]

end ControlFoundations.SmoothReference
