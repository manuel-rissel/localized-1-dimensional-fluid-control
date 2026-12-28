module
public import SingleControl.ImpulseGeneralLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Replacing the pulsed drift by the old sample and then by the cell average -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot} 
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Calibration (Grid derivative weighted integrated signedSamples)
variable {β : ℝ} {q : Cut dom T T γ h β C p l G P}
variable {c : Cells T h p} {w : κ × Fin m → ℝ} {t : ℝ}

open SingleControl.Pulse.Cartesian.Flux (times)
open SingleControl.Calibration (cut_integral)
variable {a b : ℝ}

theorem observe_ae (q : Cut dom T T γ h β C p l G P) (w : Scalar (interior A)) :
    observe q w =ᵐ[time T] fun r => ⟪q.Z r,potentialMap dom w⟫_ℝ := by
  filter_upwards [q.graph.choose_spec.2.1,Cut.rep q.graph.choose_spec.1] with r h₁ h₂
  rw [observe,← h₁,h₂,real_inner_comm (potentialMap dom w),potential_pairing,real_inner_comm]

theorem observe_integrable (q : Cut dom T T γ h β C p l G P) (w : Scalar (interior A)) :
    IntegrableOn (observe q w) (Icc 0 T) := by
  have hh : IntegrableOn (fun r => ⟪q.Z r,potentialMap dom w⟫_ℝ) (Icc 0 T) :=
    ((((curl (interior A)).comp_memLp' (Lp.memLp q.jet)).ae_eq q.graph.choose_spec.1).integrable
      (by norm_num)).inner_const _
  exact hh.congr (observe_ae q w).symm

theorem observe_integral (q : Cut dom T T γ h β C p l G P) (w : Scalar (interior A))
    (ha : 0 ≤ a) (hb : b ≤ T) (t : ℝ) :
    (∫ r in Ioc a b, cut t (observe q w) r) = integrated a b t q.jet (potentialMap dom w) := by
  rw [cut,setIntegral_indicator measurableSet_Iic]
  have hs : Ioc a b ∩ Iic t ⊆ Icc 0 T :=
    inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb))
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs ?_)
  filter_upwards [observe_ae q w,q.graph.choose_spec.1] with r he hz
  exact he.trans (congrArg (fun x => ⟪x,potentialMap dom w⟫_ℝ) hz.symm)

theorem observe_slot (q : Cut dom T T γ h β C p l G P) (w : Scalar (interior A)) (t : ℝ) :
    signedSamples p q.σ q.Z t (potentialMap dom w) =
      ∑ i, ∫ r in times (p i).stop (p i).r, q.σ i r * cut t (observe q w) r := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cut_integral (q.packed.afterZero i)]
  have hs := inter_subset_right (s := Ioc (0:ℝ) t) |>.trans (slot_in_time q.packed i)
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs ?_)
  exact (observe_ae q w).mono fun r hr => congrArg (q.σ i r * ·) hr.symm

theorem observe_cost {D : ℝ} {c : q.Control D} {hd : C ≤ D} {hs : D*h ≤ 1}
    (hc : (Cut.grid c hd hs).Controlled L R) (w : Scalar (interior A)) (ht : t ∈ Icc 0 T) :
    Variation T (Grid.cost dom D R w + L*‖recover dom w‖) (cut t (observe q w)) := by
  refine (hc.variation w).neg.cutoff (ht.1.trans ht.2) ht.1 ?_
  intro r hr
  rw [abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hc.energy r hr) (norm_nonneg _))

def meanPulse {ι : Type} (p : ι → Slot) (σ : ι → ℝ → ℝ) (h : ℝ) (i : ι) :=
  (∫ t in times (p i).stop (p i).r, σ i t) / h

theorem mean_bound {ι : Type} [Fintype ι] {p : ι → Slot}
    (q : Cut dom T T γ h β C p l G P) (i : ι) : |meanPulse p q.σ h i| ≤ C := by
  rw [meanPulse,abs_div,abs_of_pos q.schedule.step,div_le_iff₀ q.schedule.step,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (q.budget i)

theorem observe_drift (a : Prepared q D L N) (ht : t ∈ Icc 0 T) (z : Scalar (interior A)) :
    |signedSamples p q.σ q.Z t (potentialMap dom z) -
      pointSum p q.old h t (meanPulse p q.σ h) (potentialMap dom z)| ≤
      C*h*(Grid.cost dom D N z + L*‖recover dom z‖) := by
  obtain ⟨f,hf,hr⟩ := observe_cost a.uniform z ht
  have he : IntegrableOn (cut t (observe q z)) (Icc 0 T) :=
    (observe_integrable q z).indicator measurableSet_Iic
  rw [abs_sub_comm,observe_slot,pointSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((slot_variation q.packed hf.mono (ht.1.trans ht.2)).trans hr)
    (mul_nonneg q.nn q.schedule.step.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine Calibration.slot_estimate hf (q.packed.afterZero i) ?_ (observe_left a z i t)
    he (q.signal i) ?_ (q.budget i)
  · exact (slot_in_time q.packed i ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩).2
  · exact (div_mul_cancel₀ _ q.schedule.step.ne').symm

theorem observe_point (c : Cells T h p) (a : Prepared q D L N)
    (ht : t ∈ Icc 0 T) (hr : 0 ≤ R) (hw : ∀ i, |w i| ≤ R) (z : Scalar (interior A)) :
    |pointSum p q.old h t w (potentialMap dom z) - cellSum c q.jet t w (potentialMap dom z)| ≤
      m * (R*h*(Grid.cost dom D N z + L*‖recover dom z‖)) := by
  have hh := c.weighted (ht.1.trans ht.2) (observe_cost a.uniform z ht)
    ((observe_integrable q z).indicator measurableSet_Iic) (fun i => observe_left a z i t) hr hw
  refine le_trans (le_of_eq ?_) hh
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (by
    have hs := c.subset i.1
    exact (observe_integral q z (hs (left_mem_Icc.mpr (sub_le_self _ c.step.le))).1
      (hs (right_mem_Icc.mpr (sub_le_self _ c.step.le))).2 t).symm)

end SingleControl.ImpulseGeneral
