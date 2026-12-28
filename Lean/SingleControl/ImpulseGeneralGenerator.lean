module
public import SingleControl.ImpulseGeneralMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Temporal averages of the effective drift generators -/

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
variable {η : Type} [Fintype η]
open SingleControl.Calibration (derivative_curl)


/-- One generator with the per-slot weights summed over the containing cell. -/
def Cells.op (c : Cells T h p) (w : κ × Fin m → ℝ)
    (M : Scalar Ω →L[ℝ] H Ω) (r : ℝ) : Scalar Ω →L[ℝ] H Ω :=
  ∑ i, (c.interval i.1).indicator (fun _ => w i • M) r

def rate (u : V Ω T) (z : X Ω) (M : ℝ → Scalar Ω →L[ℝ] H Ω) (r : ℝ) :=
  ⟪M r (curl Ω (u r)),testGradient z⟫_ℝ

theorem Cells.rate_op (c : Cells T h p) (dom : Domain (interior A) Γ)
    (u : V (interior A) T) (z : X (interior A))
    (w : κ × Fin m → ℝ) (M : Scalar (interior A) →L[ℝ] H (interior A)) (r : ℝ) :
    rate u z (c.op w M) r =
      ∑ i, (c.interval i.1).indicator (fun s => w i *
       ⟪curl (interior A) (u s),derivative dom M (curl (interior A) z)⟫_ℝ) r := by
  rw [rate,op,sum_apply,sum_inner,derivative_curl]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : r ∈ c.interval i.1
  · rw [indicator_of_mem he,indicator_of_mem he,smul_apply,real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right]
  rw [indicator_of_notMem he,indicator_of_notMem he]
  simp

theorem Cells.average_op (c : Cells T h p) (dom : Domain (interior A) Γ)
    (u : V (interior A) T) (z : X (interior A))
    (w : κ × Fin m → ℝ) (M : Scalar (interior A) →L[ℝ] H (interior A))
    (ht : t ∈ Icc 0 T) :
    IntegrableOn (rate u z (c.op w M)) (Ioc 0 t) ∧
    (∫ r in Ioc 0 t, rate u z (c.op w M) r) =
       cellSum c u t w (derivative dom M (curl (interior A) z)) := by
  let d := derivative dom M (curl (interior A) z)
  let y (i : κ × Fin m) (r : ℝ) := w i * ⟪curl (interior A) (u r),d⟫_ℝ
  have hi (i) : IntegrableOn (y i) (Icc 0 T) :=
    ((((curl (interior A)).comp_memLp' (Lp.memLp u)).integrable
      (by norm_num)).inner_const d).const_mul (w i)
  have hm : Ioc (0:ℝ) t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [show rate u z (c.op w M) =
    (fun r => ∑ i, (c.interval i.1).indicator (y i) r) from funext (c.rate_op dom u z w M)]
  constructor
  · exact integrable_finsetSum _ fun i _ =>
      ((hi i).mono_set hm).indicator (show MeasurableSet (c.interval i.1) from measurableSet_Ioc)
  rw [c.integral_steps Prod.fst ht y hi,cellSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold y
  rw [integral_const_mul]
  rfl

end SingleControl.ImpulseGeneral
