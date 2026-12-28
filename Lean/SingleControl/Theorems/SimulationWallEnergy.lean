module
public import SingleControl.Theorems.SimulationWallCorrection

/-! # Actual unforced evolution compared to the smooth bounded path -/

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
local notation "μ" => volume.restrict Ω

open Auxiliary.Wall (field projected load)
open UniformReturn.Bounded (idle idle_end Parameters clock translations End)
open Planar.Interior.Multiple (drive)
open Planar.Interior.Passage (shift_force)

def defect (dom : Domain Ω Γ) (q : Parameters Ω l L R T) (hu : Smooth u) (t : ℝ) : H Ω :=
  project Ω (q.F t - balance dom q.ν hu t)

theorem free (dom : Domain Ω Γ) (hl : 0 < l) (q : Parameters Ω l L R T)
    (hw : Window T s t) (x : Solenoidal Ω) (hu : Smooth u)
    (hs : ∀ z ∈ Icc s t, Lions dom (slice hu z)) :
    Estimate (∫ z in s..t, magnitude (region dom) hu z)
      (∫ z in s..t, ‖defect dom q hu z‖)
      (dist x (field dom hu s)) (dist (idle dom hl s t q x) (field dom hu t)) := by
  have hle := hw.2.1.le
  refine ⟨intervalIntegral.integral_nonneg hle (fun v _ =>
    norm_nonneg (Auxiliary.gradient (region dom) (slice hu v))),
    intervalIntegral.integral_nonneg hle (fun _ _ => norm_nonneg _),?_⟩
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  obtain ⟨U,hU⟩ := idle_end dom hl hw q x
  let Y := solution dom hu q.ν hs
  let m := fun r => magnitude (region dom) hu (s+r)
  let A := fun r => gradientOperator (u (s+r))
  have hg : MemLp (fun r => balance dom q.ν hu (s+r)) 2 (volume.restrict (Icc (0:ℝ) (t-s))) :=
    ((value_cont dom (force_joint q.ν hu)).comp
      (continuous_const.add continuous_id)).continuousOn.memLp_of_subset_isCompact
        isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hm : Continuous m := (gradient_continuous (region dom) hu).comp
    (continuous_const.add continuous_id)
  have hA : ∀ᵐ r ∂volume.restrict (Icc (0:ℝ) (t-s)), ∀ i : Fin 2, ∀ᵐ z ∂μ,
      (Y.w r).val i.succ z = A r z (vectorEquiv (axis i)) :=
    (ae_restrict_mem measurableSet_Icc).mono fun r hr => (hs _ (inside s hr)).jet.2
  have hb : ∀ᵐ r ∂volume.restrict (Icc (0:ℝ) (t-s)), ∀ᵐ z ∂μ, ‖A r z‖ ≤ m r :=
    Eventually.of_forall fun r => (ae_restrict_mem dom.isOpen.measurableSet).mono fun z hz =>
      (Auxiliary.gradient (region dom) (slice hu (s+r))).norm_coe_le_norm ⟨z,subset_closure hz⟩
  have h := JumpEnergy.bounded U Y dom k (hl.le.trans q.band.1)
    (shift_force hw.1 hle hw.2.2 q.mem) hg A hA hm.integrableOn_Icc
    (Eventually.of_forall fun r => norm_nonneg (Auxiliary.gradient (region dom) (slice hu (s+r))))
    hb (right_mem_Icc.mpr (sub_nonneg.mpr hle))
  change ‖U.U (t-s) - value dom (slice hu (s+(t-s)))‖ ≤
    Real.exp (∫ z in (0:ℝ)..t-s, magnitude (region dom) hu (s+z)) *
      (‖x.val - value dom (slice hu s)‖ + ∫ z in (0:ℝ)..t-s, ‖defect dom q hu (s+z)‖) at h
  rw [hU,add_sub_cancel,absolute_time,absolute_time (fun z => ‖defect dom q hu z‖)] at h
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm,
    field_value (hs _ (right_mem_Icc.mpr hle)), field_value (hs _ (left_mem_Icc.mpr hle))]
  exact h

end SingleControl.Theorems.Simulation.Bounded
