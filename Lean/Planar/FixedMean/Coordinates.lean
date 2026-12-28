module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Physical
public import Planar.Linearised.Torus.ReturnSpace

/-! # The fluctuation space for fixed-mean control

The fixed points of mean removal are both the H¹ closure of smooth
solenoidal mean-zero directions and the full physical graph of curl.
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (strong realization realization_realize)
open PhysicalPhaseSpace (smoothStates mem_smoothStates_iff)
open Planar.Linearised.Periodic
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1300000

def zeroPhase : Submodule ℝ Phase := (erase - ContinuousLinearMap.id ℝ Phase).ker

theorem mem_zeroPhase (u : Phase) : u ∈ zeroPhase ↔ erase u = u := by
  change erase u - u = 0 ↔ _
  exact sub_eq_zero

theorem range_erase : erase.range = zeroPhase := by
  ext u
  rw [mem_zeroPhase]
  exact ⟨fun ⟨x,hx⟩ => hx ▸ erase_idem x,fun h => ⟨u,h⟩⟩

theorem phase_velocity (u : Phase) : Velocity (realization 1 u.val) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show u.val ∈ closure (smoothStates 1 : Set (TorusSobolev.Sobolev _)) from u.property)
  have hv (n : ℕ) : Velocity (realization 1 (x n)) := by
    obtain ⟨v,hv,he⟩ := (mem_smoothStates_iff 1 _).mp (hx n)
    rw [← he,realization_realize]
    exact Planar.Periodic.physical_velocity hv
  have hl := ((realization 1).continuous.tendsto _).comp ht
  constructor
  · apply (PeriodL2.isReal_pullback_iff period_pos _).mp
    apply RealSobolevReality.isClosed_isReal.mem_of_tendsto
      (((PeriodL2.pullback period_pos).continuous.tendsto _).comp hl)
    exact Eventually.of_forall fun n =>
      (PeriodL2.isReal_pullback_iff period_pos _).mpr (hv n).1
  · apply (ForceProjection.project_iff _).mp
    exact (isClosed_eq ForceProjection.project.continuous continuous_id).mem_of_tendsto hl
      (Eventually.of_forall fun n => (ForceProjection.project_iff _).mpr (hv n).2)

theorem mem_zeroPhase_mean (u : Phase) :
    u ∈ zeroPhase ↔ mean (realization 1 u.val) = 0 := by
  rw [mem_zeroPhase,erase_eq_self_iff,average_apply]
  constructor
  · intro h
    rw [realPart_apply,Prod.mk_eq_zero] at h
    funext i
    rw [← ForcedMean.real_mean (phase_velocity u).1 i]
    fin_cases i
    · exact (congrArg Complex.ofReal h.1).trans Complex.ofReal_zero
    · exact (congrArg Complex.ofReal h.2).trans Complex.ofReal_zero
  · intro h
    rw [h,map_zero]

theorem mem_zeroPhase_iff (u : Phase) :
    u ∈ zeroPhase ↔ u.val ∈ (strong 1).topologicalClosure := by
  rw [mem_zeroPhase_mean]
  constructor
  · intro hm
    obtain ⟨y,hy,_⟩ := (H1.range_iff _).mpr ⟨phase_velocity u,hm,
      SobolevNorm.memHs 1 (PeriodRealSobolev.rescale period_pos _ u.val)⟩
    obtain ⟨x,hx⟩ := Return.phase_range y
    exact Return.phase_injective (hx.trans hy) ▸ x.property
  · intro h
    exact Return.phase_mean ⟨u.val,h⟩

theorem closure_le : (strong 1).topologicalClosure ≤ ForcedEvolution.phase 1 :=
  Submodule.topologicalClosure_mono (show strong 1 ≤ smoothStates 1 from inf_le_left)

def unitCoordinates : ↥zeroPhase ≃L[ℝ] Return.UnitPhase where
  toFun u := ⟨u.val.val,(mem_zeroPhase_iff _).mp u.property⟩
  invFun x := ⟨⟨x.val,closure_le x.property⟩,(mem_zeroPhase_iff _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def coordinates : ↥zeroPhase ≃L[ℝ] H1.State := unitCoordinates.trans Return.coordinates

theorem coordinates_field (u : ↥zeroPhase) :
    H1.field (coordinates u) = realization 1 u.val.val :=
  Return.coordinates_field (unitCoordinates u)

theorem coordinates_norm (u : ↥zeroPhase) :
    hsNorm 1 (H1.field (coordinates u)) = period * (period * ‖u‖) := by
  rw [coordinates_field]
  exact Return.phase_norm (unitCoordinates u)

theorem coordinates_curl (u : ↥zeroPhase) :
    Planar.Extras.TorusCurl.IsCurl (realization 1 u.val.val)
      (Planar.Linearised.Periodic.encode (H1.curl (coordinates u))) := by
  rw [← coordinates_field]
  exact H1.isCurl _

end Planar.FixedMean
