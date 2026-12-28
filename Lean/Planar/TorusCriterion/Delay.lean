module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Closure

/-! # A positive free interval from order one to arbitrary order -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 450000

open ControlFoundations.Registry
open PhysicalPhaseSpace (smoothStates mem_smoothStates_iff)
open PhysicalObservations (realization realization_realize)
open ForcedEvolution (phase solution_restrict)
open ForcedSpace (direction)
open TerminalSmoothing
open FiniteControls
open PhysicalSobolevLowering (lowerNat lowerNat_realize)

variable {m r : ℕ} {ν T b : ℝ} {f : ℝ → L2} {K : Type} [TopologicalSpace K] [CompactSpace K]

def lowerStrong (hm : 1 ≤ m) : strong m →L[ℝ] strong 1 :=
  ((lowerNat 1 m hm).restrictScalars ℝ).restrict fun x hx => by
    obtain ⟨u,hu,hμ,rfl⟩ := (mem_strong_iff m x).mp hx
    change lowerNat 1 m hm (realize m u) ∈ strong 1
    rw [lowerNat_realize]
    exact (mem_strong_iff _ _).mpr ⟨u,hu,hμ,rfl⟩

theorem lower_strong_realization (hm : 1 ≤ m) (x : strong m) :
    realization 1 (lowerStrong hm x).val = realization m x.val := by
  obtain ⟨v,hv⟩ := x
  obtain ⟨u,_,_,rfl⟩ := (mem_strong_iff m v).mp hv
  change realization 1 (lowerNat 1 m hm (realize m u)) = realization m (realize m u)
  rw [lowerNat_realize,realization_realize,realization_realize]

/-- Change the input order of the terminal-gap argument. At the fixed
positive gap the smoothing operator acts on the full energy space. -/
theorem fixed_mixed_gap (he : ForcedReach.FreeEndpoint 1 ν T f) (hν : 0 < ν) (hf : PrescribedForce r T f)
    (hb : 0 ≤ b) (hbT : b < T) {X Y : C(K,phase (max 2 r))}
    (hfree : FreeFamily ν f b T X Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ U : C(K,phase 1),
      (∀ p, dist (realization 1 (U p).val) (realization (max 2 r) (X p).val) < ρ) →
      ∃ Z : C(K,phase (max 2 r)), (∀ p, ∃ u, Solution ν (T-b) (realization 1 (U p).val)
        (fun t => f (b+t)) u ∧ u (T-b) = realization (max 2 r) (Z p).val) ∧ dist Z Y < ε := by
  let m := max 2 r
  have hd := sub_pos.mpr hbT
  have hshift := ForceCost.shift_prescribed hf hb hd.le (show b+(T-b) ≤ T by rw [add_sub_cancel])
  obtain ⟨S,hS⟩ := gap_endpoint hν hf hb le_rfl hbT
  have hvel (x : phase m) : Velocity (realization m x.val) := by
    obtain ⟨F,hF⟩ := ForcedEvolution.free_endpoint hν hf b T hb le_rfl hbT
    obtain ⟨u,hu,_⟩ := hF x
    exact hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hd.le⟩
  let J : C(phase m,{x : L2 // Velocity x}) :=
    ⟨fun x => ⟨realization m x.val,hvel x⟩,
      ((realization m).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hvel' (x : phase 1) : Velocity (realization 1 x.val) := by
    obtain ⟨F,hF⟩ := he b T hb le_rfl hbT
    obtain ⟨u,hu,_⟩ := hF x
    exact hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hd.le⟩
  let J' : C(phase 1,{x : L2 // Velocity x}) :=
    ⟨fun x => ⟨realization 1 x.val,hvel' x⟩,
      ((realization 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hY : S.comp (J.comp X) = Y := by
    ext1 p
    apply Subtype.ext
    apply realization_injective m
    obtain ⟨u,hu,he⟩ := hS (J (X p))
    obtain ⟨v,hv,hve⟩ := hfree p
    exact he.trans ((EnergyComparison.unique hν hd hshift hu hv
      (right_mem_Icc.mpr hd.le)).trans hve)
  have hc : Continuous (fun V : C(K,{x : L2 // Velocity x}) => S.comp V) :=
    ContinuousMap.continuous_postcomp S
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := J.comp X)) ε hε
  refine ⟨ρ,hρ,?_⟩
  intro U hU
  refine ⟨S.comp (J'.comp U),?_,?_⟩
  · intro p
    obtain ⟨u,hu,he⟩ := hS (J' (U p))
    exact ⟨u,hu,he.symm⟩
  · rw [← hY]
    exact hclose ((ContinuousMap.dist_lt_iff hρ).mpr hU)

end Planar.TorusCriterion
