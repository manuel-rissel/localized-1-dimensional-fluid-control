module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReturnTransport
public import Planar.Linearised.Torus.ReturnCurl
public import Planar.Linearised.Torus.ReturnPath
public import Planar.Linearised.Torus.ReturnSpace
public import Planar.TorusCriterion.Closure

/-! # Dynamics of smooth periodic return pairs in physical coordinates

The two vorticity transport terms are obtained by taking curl in
the unit-cell equation. The change of length and the change of velocity
cancel in the curl. The original time variable is unchanged.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Return

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff representativeField
  lift_representativeField)
open LinearizedVorticityOperator (mixed realize_mixed)
open GlobalVectorCalculus (planarCurl)
open Planar.TorusCriterion (Driven)
open Planar.FourierControl (Linearized propagates smoothPairs)
open Planar.Extras.TorusCurl (K)
open scoped ContDiff Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {S : ℝ} {F : SmoothField} {Y W : ℝ → SmoothField}
local notation "I" => Time S

/-- Physical realization of a time-dependent unit-cell reference field. -/
def background (Y : ℝ → SmoothField) (t : ℝ) := representativeField (Y t)

theorem curl_smooth (v : SmoothField) (x : UnitPhase) (hx : x.val = realize 1 v) :
    H1.curl (coordinates x) = curlMap (realize 1 v) :=
  by
    apply Lp.ext
    filter_upwards [curl_ae (representativeField v) (smooth_rep v)
      (coordinates_smooth v x hx).symm,curlMap_ae v] with q h₁ h₂
    exact h₁.trans h₂.symm

theorem curl_coordinates (x : UnitPhase) : H1.curl (coordinates x) = curlMap x.val := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x.val ∈ closure (strong 1 : Set Planar.FourierControl.H1) from x.property)
  let b : ℕ → UnitPhase := fun n => ⟨a n,(strong 1).le_topologicalClosure (ha n)⟩
  have hb : Tendsto b atTop (𝓝 x) := tendsto_subtype_rng.mpr ht
  refine tendsto_nhds_unique (((H1.curl.continuous.comp coordinates.continuous).tendsto x).comp hb)
    (((curlMap.continuous.tendsto _).comp ht).congr ?_)
  intro n
  obtain ⟨v,_,_,he⟩ := (mem_strong_iff _ _).mp (ha n)
  exact (congrArg curlMap he.symm).trans (curl_smooth v (b n) he.symm).symm

theorem reconstructed (v : SmoothField) (hv : v ∈ solenoidalFields) (hm : physicalMean v = 0) :
    K (encode (curlMap (realize 1 v))) = toL2 (representativeField v) := by
  let x : UnitPhase := ⟨_,phase_mem v hv hm⟩
  rw [← curl_smooth v x rfl,← H1.field_eq,coordinates_smooth v x rfl]

theorem correction_formula (A : Operators S (background Y)) (t : I)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (hm : physicalMean v = 0) :
    ∀ᵐ q ∂haar, (perturbation A.path).op t (curlMap (realize 1 v)) q =
      fderiv ℝ (planarCurl (lift (representativeField (Y t)))) (representative q)
        (representativeField v q) := by
  have hp := perturbation_ae A.path t (curlMap (realize 1 v))
  rw [reconstructed v hv hm] at hp
  filter_upwards [hp,Momentum.toL2_component_ae (representativeField v) 0,
    Momentum.toL2_component_ae (representativeField v) 1] with q hq h₀ h₁
  rw [hq, Fin.sum_univ_two, h₀, h₁, Complex.ofReal_re, Complex.ofReal_re]
  exact (PhysicalStress.clm_apply_coordinates
    (fderiv ℝ (planarCurl (lift (representativeField (Y t)))) (representative q))
    (representativeField v q)).symm

theorem mixed_identity (A : Operators S (background Y)) (t : I)
    (hy : Y t ∈ solenoidalFields) (v : SmoothField) (hv : v ∈ solenoidalFields)
    (hm : physicalMean v = 0) :
    curlMap (realize 1 (mixed (Y t) v)) =
      scalar 0 (A.advection 0 t (ofSmooth 1 (RealCurl.field v))) +
      (perturbation A.path).op t (curlMap (realize 1 v)) := by
  have hr : scalarLift (readScalar (ofSmooth 2 (RealCurl.field v))) =
      planarCurl (lift (representativeField v)) := by
    rw [readScalar_lift,lift_representativeField]
    funext p
    exact (physical_curl v p).symm
  have ha := A.advection_ae 0 t (RealCurl.field v)
  rw [hr] at ha
  apply Lp.ext
  filter_upwards [curlMap_mixed _ _ hy hv,ha,correction_formula A t v hv hm,
    Lp.coeFn_add (scalar 0 (A.advection 0 t (ofSmooth 1 (RealCurl.field v))))
      ((perturbation A.path).op t (curlMap (realize 1 v)))] with q he hq hp hu
  rw [hu,Pi.add_apply,hq,hp]
  exact he

theorem mean_at (hy : Driven F S Y) (s b : I) (hw : Linearized Y s b W)
    (hm : physicalMean (W s) = 0) (t : I) (hst : s ≤ t) (htb : t ≤ b) :
    physicalMean (W t) = 0 := by
  have hs : (s:ℝ) ∈ Icc 0 (t:ℝ) := ⟨s.property.1,hst⟩
  have hi : Icc (s:ℝ) t ⊆ Icc (s:ℝ) b := Icc_subset_Icc le_rfl htb
  have hd : Linearized Y s t W :=
    ⟨fun r hr => hw.sol r (hi hr),fun m r hr => hw.deriv m r (hi hr)⟩
  exact (Planar.TorusCriterion.mean_transport (hy.initial t.property.2) hs hd).trans hm

/-- The physical vorticity of a smooth comparison pair solves (A.17)
on the interval of that pair, with the same initial time. -/
theorem smooth_orbit (A : Operators S (background Y)) (hy : Driven F S Y)
    (s b : I) (hs : s ≤ b) (hw : Linearized Y s b W) (hm : physicalMean (W s) = 0) :
    curlMap (realize 1 (W b)) = A.solution (curlMap (realize 1 (W s))) 0 (s,b) := by
  let w := fun r => curlMap (realize 1 (W r))
  apply A.homogeneous_identification s b hs w
  intro t hst htb
  have ht : (t:ℝ) ∈ Icc (s:ℝ) b := ⟨hst,htb⟩
  have hd := hw.deriv 1 _ ht
  rw [← realize_mixed] at hd
  have he := curlMap.hasFDerivAt.comp_hasDerivAt (t:ℝ) hd
  rw [map_neg] at he
  have hp := A.transport_product s t w _ he (RealCurl.field (W t)) (curlMap_scalar _)
  rw [mixed_identity A t (hy.sol t t.property) (W t) (hw.sol t ht)
    (mean_at hy s b hw hm t hst htb),neg_add_rev,add_assoc,neg_add_cancel,add_zero] at hp
  exact hp

end Planar.Linearised.Periodic.Return
