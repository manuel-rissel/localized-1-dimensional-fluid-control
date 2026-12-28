module
public import SingleControl.Theorems.SimulationWallEnergy

/-! # The exact integral impulse in the bounded comparison -/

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
open Planar.Interior.Multiple (drive)
open Planar.Interior.Passage (shift_force)

/-- Ambient force, prescribed solenoidal auxiliary force and the balance
of the comparator, in the actual tangent velocity space. -/
def residual (dom : Domain Ω Γ) (q : Parameters Ω l L R T) (hu : Smooth u)
    (d : ℝ → Solenoidal Ω) (t : ℝ) : H Ω :=
  defect dom q hu t + (d t).val

theorem residual_integrable (dom : Domain Ω Γ) (q : Parameters Ω l L R T)
    (hu : Smooth u) (hd : Smooth D) (hw : Window T s t) :
    IntegrableOn (residual dom q hu (field dom hd)) (Icc s t) := by
  let _ : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hf : IntegrableOn q.F (Icc s t) :=
    (show IntegrableOn q.F (Icc 0 T) volume from q.mem.integrable (by norm_num)).mono_set
      (Icc_subset_Icc hw.1 hw.2.2)
  have hg : Continuous (balance dom q.ν hu) := value_cont dom (force_joint q.ν hu)
  exact ((project Ω).integrable_comp (hf.sub hg.integrableOn_Icc)).add
    (continuous_subtype_val.comp (Wall.field_continuous dom hd)).integrableOn_Icc

theorem residual_identity (dom : Domain Ω Γ) (q : Parameters Ω l L R T)
    (hu : Smooth u) (hd : Smooth D) (s t : ℝ) :
    defect dom q (corrected_joint hu hd s) t =
      residual dom q hu (field dom hd) t +
        (field dom (change_joint hu (primitive_joint hd s) q.ν) t).val := by
  have he : balance dom q.ν (corrected_joint hu hd s) t =
      balance dom q.ν hu t - value dom (slice hd t) -
        value dom (slice (change_joint hu (primitive_joint hd s) q.ν) t) := by
    unfold balance
    rw [← value_sub dom (slice (force_joint q.ν hu) t) (slice hd t)]
    rw [← value_sub dom ((slice (force_joint q.ν hu) t).sub (slice hd t))
      (slice (change_joint hu (primitive_joint hd s) q.ν) t)]
    exact value_eq dom (corrected_force q.ν hu hd s t)
  change project Ω (q.F t - balance dom q.ν (corrected_joint hu hd s) t) =
    project Ω (q.F t - balance dom q.ν hu t) + project Ω (value dom (slice hd t)) +
      project Ω (value dom (slice (change_joint hu (primitive_joint hd s) q.ν) t))
  rw [he,← map_add,← map_add]
  congr 1
  abel

def rate (dom : Domain Ω Γ) (L W M δ : ℝ) := residualRate ‖load dom‖ L W M δ

theorem cell (dom : Domain Ω Γ) (hl : 0 < l) (q : Parameters Ω l L R T) (hw : Window T s t)
    (hu : Smooth u) (hd : Smooth D) (hδ : t-s ≤ δ) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hs : ∀ v ∈ Icc s t, Lions dom (slice hu v))
    (hD : ∀ v ∈ Icc s t, Lions dom (slice hd v))
    (hb : ∀ x ∈ closure Ω, ∀ v ∈ Icc s t, Through 1 (u v) x W)
    (hc : ∀ x ∈ closure Ω, ∀ v ∈ Icc s t, Through 2 (D v) x M)
    (x Z : Solenoidal Ω) :
    Estimate (cost (magnitude (region dom) hu) (gradientRate M δ) s t)
      (cost (fun v => ‖residual dom q hu (field dom hd) v‖) (rate dom L W M δ) s t)
      (dist x (field dom hu s))
      (dist (idle dom hl s t q x + ((∫ v in s..t, field dom hd v) + Z))
        (field dom hu t + Z)) := by
  have hst := hw.2.1.le
  have he := free dom hl q hw x (corrected_joint hu hd s) (fun v hv =>
    (hs _ hv).sub (Lions.primitive (hd := hd) hv.1 (fun z hz => hD z ⟨hz.1,hz.2.trans hv.2⟩)))
  rw [field_corrected dom hu hd hst,field_corrected dom hu hd le_rfl,
    intervalIntegral.integral_same, sub_zero] at he
  have hz (a b c Z : Solenoidal Ω) : dist (a + (b + Z)) (c + Z) = dist a (c-b) := by
    rw [← add_assoc,dist_add_right,dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]
  rw [hz]
  have hν : |q.ν| ≤ L := by rw [abs_of_pos (hl.trans_le q.band.1)]; exact q.band.2
  have hcost := Wall.cell_costs dom hu hd hst hδ hν hM hW hb hc
  have hr := enlarge_residual hst zero_le_one (residual_integrable dom q hu hd hw)
    (continuous_subtype_val.comp
      (Wall.field_continuous dom (change_joint hu (primitive_joint hd s) q.ν)))
    (residual_identity dom q hu hd s)
  simp only [one_mul,Function.comp_apply] at hr
  exact accumulate he dist_nonneg hcost hr

end SingleControl.Theorems.Simulation.Bounded
