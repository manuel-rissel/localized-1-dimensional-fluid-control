module
public import SingleControl.ImpulseGeneralCells
public import SingleControl.ImpulseGeneralLeft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Lipschitz bounds for the weighted jump and cell samples -/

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

def pointSum {ι : Type} [Fintype ι] (p : ι → Slot) (old : ι → Scalar Ω)
    (h t : ℝ) (w : ι → ℝ) (d : Scalar Ω) :=
  ∑ i, w i * (h * (if (p i).stop ≤ t then ⟪old i,d⟫_ℝ else 0))

def cellSum (c : Cells T h p) (v : V (interior A) T) (t : ℝ)
    (w : κ × Fin m → ℝ) (d : Scalar (interior A)) :=
  ∑ i, w i * integrated ((c.J i.1).stop-h) (c.J i.1).stop t v d

theorem point_lip {ι : Type} [Fintype ι] {p : ι → Slot} {old : ι → Scalar Ω} {S w : ι → ℝ}
    (b : Weights h N N p S) (ho : ∀ i, ‖old i‖ ≤ S i)
    (hr : 0 ≤ R) (hw : ∀ i, |w i| ≤ R) (d e : Scalar Ω) :
    |pointSum p old h t w d - pointSum p old h t w e| ≤ R*(2*N)*‖d-e‖ := by
  rw [pointSum,pointSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b.sum_peak hr)
    (norm_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,← mul_sub,abs_mul,mul_assoc,abs_mul,abs_of_pos b.step]
  refine mul_le_mul (hw i) ?_ (by have := b.step; positivity) hr
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ b.step.le
  split_ifs
  · rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ho i) (norm_nonneg _))
  rw [sub_zero,abs_zero]
  exact mul_nonneg (b.peak _) (norm_nonneg _)

theorem curl_mass {v : V Ω T} (ht : 0 ≤ T)
    (hv : ‖(curl Ω).compLpL 2 (time T) v‖ ≤ L) :
    (∫ r in Ioc 0 T, ‖curl Ω (v r)‖) ≤ T+L^2 := by
  have hh := (curl Ω).comp_memLp' (Lp.memLp v)
  have hi : IntegrableOn (fun r => ‖curl Ω (v r)‖) (Icc 0 T) :=
    (hh.integrable (by norm_num)).norm
  have hj : IntegrableOn (fun r => ‖curl Ω (v r)‖^2) (Icc 0 T) :=
    hh.integrable_norm_pow (by norm_num)
  have hk : IntegrableOn (fun _ => (1:ℝ)) (Ioc 0 T) := integrableOn_const (by simp)
  have hl := hj.mono_set Ioc_subset_Icc_self
  have hm := integral_mono (hi.mono_set Ioc_subset_Icc_self) (hk.add hl) (fun r => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖curl Ω (v r)‖-1/2)])
  simp only [Pi.add_apply] at hm
  rw [integral_add hk hl,setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left ht,
      smul_eq_mul,mul_one,Kinetic.curl_integral] at hm
  exact hm.trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hv 2))

theorem cell_lip (c : Cells T h p) (v : V (interior A) T)
    (ht : 0 ≤ T) (hv : ‖(curl (interior A)).compLpL 2 (time T) v‖ ≤ L)
    (hr : 0 ≤ R) (hw : ∀ i, |w i| ≤ R) (d e : Scalar (interior A)) :
    |cellSum c v t w d - cellSum c v t w e| ≤ m * (R*(T+L^2))*‖d-e‖ := by
  let z (r : ℝ) := ‖curl (interior A) (v r)‖
  have hi : IntegrableOn z (Icc 0 T) :=
    (((curl (interior A)).comp_memLp' (Lp.memLp v)).integrable (by norm_num)).norm
  have hh : (∑ i, ∫ r in c.interval i ∩ Iic t, z r) ≤ T+L^2 := by
    refine (History.disjoint_integrals (hi.mono_set Ioc_subset_Icc_self)
      (fun _ _ => norm_nonneg _) (fun _ _ => measurableSet_Ioc.inter measurableSet_Iic)
      ?_ ?_).trans (curl_mass ht hv)
    · intro i _ r h
      have hs := c.subset i
      exact ⟨(hs (left_mem_Icc.mpr (sub_le_self _ c.step.le))).1.trans_lt h.1.1,
        (hs (Ioc_subset_Icc_self h.1)).2⟩
    · exact fun i _ j _ hn => (c.disjoint hn).mono inter_subset_left inter_subset_left
  rw [cellSum,cellSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_prod_type_right]
  refine (Finset.sum_le_card_nsmul _ _ (R*(T+L^2)*‖d-e‖) ?_).trans_eq
    (by simp [mul_assoc])
  intro j _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hr)
    (norm_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs := c.subset i
  have ha := (hs (left_mem_Icc.mpr (sub_le_self _ c.step.le))).1
  have hb := (hs (right_mem_Icc.mpr (sub_le_self _ c.step.le))).2
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul (hw _) (Calibration.integrated_bound ha hb t v d e) (abs_nonneg _) hr

end SingleControl.ImpulseGeneral
