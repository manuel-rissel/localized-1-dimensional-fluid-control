module
public import SingleControl.Theorems.SimulationWallSolution
public import FlowAnalysis.PeriodicCoreField

/-! # The exact primitive respects both wall conditions -/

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

open Auxiliary.Wall (field projected load)
open UniformReturn.Bounded (idle idle_end Parameters clock translations End)

open FlowAnalysis.GlobalVectorCalculus (directional_sub)

theorem Lions.sub {hw : ContDiff ℝ ∞ w} {hz : ContDiff ℝ ∞ z}
    (h : Lions dom hw) (h' : Lions dom hz) : Lions dom (hw.sub hz) := by
  refine ⟨?_,?_,?_⟩
  · rw [value_sub dom hw hz]
    exact (Solenoidal Ω).sub_mem h.tangent h'.tangent
  · intro x hx
    exact (FlowAnalysis.PeriodicCoreField.divergence_sub hw hz x).trans
      (by rw [h.div x hx,h'.div x hx,sub_zero])
  · intro x hx
    have hd := hw.differentiable (by simp) x
    have he := hz.differentiable (by simp) x
    have hc : planarCurl (w-z) x = planarCurl w x - planarCurl z x := by
      simp only [planarCurl,Pi.sub_apply,Prod.snd_sub,Prod.fst_sub,
        directional_sub hd.fst he.fst,directional_sub hd.snd he.snd]
      abel
    change planarCurl (w-z) x = 0
    rw [hc,h.wall _ hx,h'.wall _ hx,sub_zero]

theorem Lions.primitive {hd : Smooth D} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, Lions dom (slice hd r)) :
    Lions dom (slice (primitive_joint hd s) t) := by
  refine ⟨?_,fun x hx => divergence_zero hd hst (fun r hr => (h r hr).div x hx),
    fun x hx => curl_zero hd hst (fun r hr => (h r hr).wall x hx)⟩
  rw [primitive_value dom hd hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_mem (isClosed_solenoidal Ω) (value_cont dom hd)
    (fun r hr => (h r hr).tangent)

theorem field_value {hu : Smooth u} (h : Lions dom (slice hu t)) :
    (field dom hu t).val = value dom (slice hu t) :=
  congrArg Subtype.val
    ((Solenoidal Ω).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,h.tangent⟩)

theorem field_corrected (dom : Domain Ω Γ) (hu : Smooth u) (hd : Smooth D) (hst : s ≤ t) :
    field dom (corrected_joint hu hd s) t =
      field dom hu t - ∫ v in s..t, field dom hd v := by
  rw [← Wall.exact_integral dom hd hst]
  let f := restriction (region dom) (slice hu t).continuous
  let g := restriction (region dom) (primitive_smooth hd hst).continuous
  change projected dom (f-g) = projected dom f - projected dom g
  rw [map_sub]

end SingleControl.Theorems.Simulation.Bounded
