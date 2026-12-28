module
public import SingleControl.ImpulseGeneralScalar
public import SingleControl.AppendixWallCorrection
public import SingleControl.AppendixWallImpulseMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Identification of an averaged arclength load -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame J}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot} 
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Calibration (Grid derivative weighted integrated signedSamples)
variable {β : ℝ} {q : Cut dom T T γ h β C p l G P}
variable {c : Cells T h p} {w : κ × Fin m → ℝ} {t : ℝ}
open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall fresh wallLoad wallLoad_test)


omit [Fintype κ] in
theorem Cells.integral_steps {ι : Type} [Fintype ι] (c : Cells T h p) (idx : ι → κ)
    (ht : t ∈ Icc 0 T) (y : ι → ℝ → ℝ) (hi : ∀ i, IntegrableOn (y i) (Icc 0 T)) :
    (∫ r in Ioc (0:ℝ) t, ∑ i, (c.interval (idx i)).indicator (y i) r) =
    ∑ i, ∫ r in c.interval (idx i) ∩ Iic t, y i r := by
  have hm : Ioc (0:ℝ) t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [integral_finsetSum _ (fun i _ =>
    ((hi i).mono_set hm).indicator (show MeasurableSet (c.interval (idx i)) from measurableSet_Ioc))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Ioc (0:ℝ) t ∩ c.interval (idx i) = c.interval (idx i) ∩ Iic t := by
    have ha := (c.subset (idx i) (left_mem_Icc.mpr (sub_le_self _ c.step.le))).1
    exact Set.ext fun r => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans_lt h.1.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_indicator (show MeasurableSet (c.interval (idx i)) from measurableSet_Ioc),he]

def wallPrimitive (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (Z : Correction J T) (t : ℝ) : Scalar (interior A) →L[ℝ] ℝ :=
  ∫ r in Ioc (0:ℝ) t, wallLoad tube dom (Z r)

theorem wallPrimitive_apply (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (Z : Correction J T) (ht : t ∈ Icc 0 T) (z : Scalar (interior A)) :
    wallPrimitive tube dom Z t z = ∫ r in Ioc (0:ℝ) t, wallLoad tube dom (Z r) z := by
  have hm : Ioc (0:ℝ) t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi : IntegrableOn (fun r => wallLoad tube dom (Z r)) (Icc 0 T) :=
    ((wallLoad tube dom).comp_memLp' (Lp.memLp Z)).integrable (by norm_num)
  exact ContinuousLinearMap.integral_apply (hi.mono_set hm) z

theorem wallPrimitive_curl (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (Z : Correction J T) (ht : t ∈ Icc 0 T) (z : X (interior A)) :
    wallPrimitive tube dom Z t (curl (interior A) z) =
      ∫ r in (0:ℝ)..t, correction tube dom T Z r z := by
  refine (wallPrimitive_apply tube dom Z ht _).trans ?_
  rw [intervalIntegral.integral_of_le ht.1]
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  refine integral_congr_ae ?_
  filter_upwards [(correction_ae tube dom Z).filter_mono (ae_mono hm)] with r hr
  exact (hr z).symm

def StepWall (c : Cells T h p) (d : κ → Wall J) (Z : Correction J T) : Prop :=
  ∀ᵐ r ∂time T, Z r = ∑ i, (c.interval i).indicator (fun _ => d i) r

theorem wallPrimitive_step (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (ht : t ∈ Icc 0 T) {Z : Correction J T} {d : κ → Wall J} (hs : StepWall c d Z)
    (z : Scalar (interior A)) :
    wallPrimitive tube dom Z t z =
      ∑ i, ∫ _ in c.interval i ∩ Iic t, wallLoad tube dom (d i) z := by
  refine (wallPrimitive_apply tube dom Z ht z).trans ?_
  refine Eq.trans ?_ (c.integral_steps id ht (fun i _ => wallLoad tube dom (d i) z)
    (fun i => integrableOn_const (by simp)))
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  refine integral_congr_ae ?_
  filter_upwards [hs.filter_mono (ae_mono hm)] with r hr
  rw [hr,map_sum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : r ∈ c.interval i <;> simp [hi]

end SingleControl.ImpulseGeneral
