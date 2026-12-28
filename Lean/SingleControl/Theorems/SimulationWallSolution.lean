module
public import SingleControl.Theorems.SimulationWallPair

/-! # The bounded smooth velocity solves the genuine weak comparison equation -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Bounded
open Set Filter MeasureTheory Auxiliary LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (transport)
open FlowAnalysis.ViscousProfiles (negativeLaplacian negativeLaplacian_contDiff)
open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open Planar.WallData (read read_ae joint_read region)
open Planar.Linearised.Wall (project)
open Planar.Interior.SmoothReturn (Through)
open Energy (gradientOperator)
open UniformReturn (space Window)
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w z : Plane → Plane}
  {u D : ℝ → Plane → Plane} {s t ν T l L R W M δ : ℝ}

open FlowAnalysis.CoreTransportSobolev (transport_contDiff)

def balance (dom : Domain Ω Γ) (ν : ℝ) (hu : Smooth u) (r : ℝ) : H Ω :=
  value dom (slice (force_joint ν hu) r)

theorem balance_split (dom : Domain Ω Γ) (ν : ℝ) (hu : Smooth u) (r : ℝ) :
    balance dom ν hu r = value dom (slice (dt_joint hu) r) +
      ν • value dom (negativeLaplacian_contDiff (slice hu r)) +
      value dom (transport_contDiff (slice hu r) (slice hu r)) := by
  let K := region dom
  let f := restriction K (slice (dt_joint hu) r).continuous
  let g := restriction K (negativeLaplacian_contDiff (slice hu r)).continuous
  let h := restriction K (transport_contDiff (slice hu r) (slice hu r)).continuous
  change Wall.load dom (f + ν • g + h) = Wall.load dom f + ν • Wall.load dom g + Wall.load dom h
  rw [map_add,map_add,map_smul]

theorem primitive_value (dom : Domain Ω Γ) (hd : Smooth D) (hst : s ≤ t) :
    value dom (slice (primitive_joint hd s) t) = ∫ v in s..t, value dom (slice hd v) := by
  unfold value
  rw [restriction_integral hd hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc]
  exact ((Wall.load dom).integral_comp_comm
    (restriction_continuous (region dom) hd).integrableOn_Icc).symm

theorem value_eq {hw : ContDiff ℝ ∞ w} {hz : ContDiff ℝ ∞ z}
    (dom : Domain Ω Γ) (he : w = z) : value dom hw = value dom hz := by
  subst z
  rfl

theorem increment (dom : Domain Ω Γ) (hu : Smooth u) (hst : s ≤ t) :
    value dom (slice hu t) - value dom (slice hu s) =
      ∫ v in s..t, value dom (slice (dt_joint hu) v) := by
  rw [← primitive_value dom (dt_joint hu) hst,← value_sub]
  apply value_eq
  funext x
  have hc : Continuous (fun r => timeDerivative u r x) :=
    (dt_joint hu).continuous.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => u v x)
    (fun v _ => hasDerivAt_timeDerivative _ hu v x) (hc.intervalIntegrable s t)).symm

theorem inside (s : ℝ) {v : ℝ} (hv : v ∈ Icc 0 (t-s)) : s+v ∈ Icc s t :=
  ⟨le_add_of_nonneg_right hv.1,by linarith only [hv.2]⟩

theorem equation (dom : Domain Ω Γ) (hu : Smooth u) (ν : ℝ)
    (hs : ∀ r ∈ Icc s t, Lions dom (slice hu r))
    {K : ℝ} (l : VelocityInterpolation Ω K) (v : ℝ) (hv : v ∈ Icc 0 (t-s)) (y : X Ω) :
    ⟪val Ω y,value dom (slice hu (s+v))⟫_ℝ = ⟪val Ω y,value dom (slice hu s)⟫_ℝ +
       ∫ r in (0:ℝ)..v, velocityRHS l ν (fun r => balance dom ν hu (s+r))
         (fun r => state dom (slice hu (s+r))) r y := by
  let L := innerSL ℝ (val Ω y)
  have hi := increment (s := s) dom hu (le_add_of_nonneg_right hv.1)
  have htime := absolute_time (fun r => value dom (slice (dt_joint hu) r)) s (s+v)
  rw [add_sub_cancel_left] at htime
  rw [← htime] at hi
  have hc : Continuous (fun r => value dom (slice (dt_joint hu) (s+r))) :=
    (value_cont dom (dt_joint hu)).comp (continuous_const.add continuous_id)
  rw [← sub_eq_iff_eq_add',← inner_sub_right,hi]
  refine (L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 v)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hv.1] at hr
  have hz := hs (s+r) (inside s (show r ∈ Icc 0 (t-s) from ⟨hr.1,hr.2.trans hv.2⟩))
  simp only [velocityRHS_apply,balance_split,inner_add_right,real_inner_smul_right,
    hz.viscous,hz.convection l]
  change ⟪val Ω y,value dom (slice (dt_joint hu) (s+r))⟫_ℝ = _
  ring

def solution (dom : Domain Ω Γ) (hu : Smooth u) (ν : ℝ) (hs : ∀ r ∈ Icc s t, Lions dom (slice hu r)) :
    EnergyVelocity Ω ν (t-s) (value dom (slice hu s)) (fun r => balance dom ν hu (s+r)) where
  U r := value dom (slice hu (s+r))
  w r := state dom (slice hu (s+r))
  continuous := ((value_cont dom hu).comp (continuous_const.add continuous_id)).continuousOn
  initial := value_eq dom (by rw [add_zero])
  tangent r hr := (hs _ (inside s hr)).tangent
  energy := ((state_cont dom hu).comp (continuous_const.add continuous_id)).continuousOn.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)
  agrees := (ae_restrict_mem measurableSet_Icc).mono fun _ hr => (hs _ (inside s hr)).jet.1.symm
  equation := fun l v hv y => equation dom hu ν hs l v hv y

end SingleControl.Theorems.Simulation.Bounded
