module
public import SingleControl.ImpulseGeneralSource
public import SingleControl.CalibrationSlotVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weighted quadrature for several slots per cell -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
variable {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {T h C R : ℝ} {u g : ℝ → ℝ} {w v : κ × Fin m → ℝ}
open SingleControl.Pulse.Cartesian.Flux (times)

/-- A cell is represented by the same time-window data as a slot, with
radius √h. There can be an arbitrary fixed finite number of slots per cell. -/
structure Cells (T h : ℝ) (p : κ × Fin m → Slot) where
  J : κ → Slot
  step : 0 < h
  packed : Packed T T J
  duration : ∀ i, (J i).r^2 = h
  inside : ∀ i, (p i).stop ∈ Ioc ((J i.1).stop-h) (J i.1).stop

def Cells.interval (c : Cells T h p) (i : κ) := Ioc ((c.J i).stop-h) (c.J i).stop

omit [Fintype κ] in
theorem Cells.subset (c : Cells T h p) (i : κ) :
    Icc ((c.J i).stop-h) (c.J i).stop ⊆ Icc 0 T := by
  simpa only [times,c.duration] using slot_in_time c.packed i

omit [Fintype κ] in
theorem Cells.disjoint (c : Cells T h p) :
    Pairwise (fun i j => Disjoint (c.interval i) (c.interval j)) := by
  intro i j hij
  unfold interval
  rcases le_total (c.J i).stop (c.J j).stop with h₁|h₁
  · have hs := slot_order c.packed hij h₁
    rw [c.duration] at hs
    exact Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_of_le_right hs))
  · have hs := slot_order c.packed (Ne.symm hij) h₁
    rw [c.duration] at hs
    exact Ioc_disjoint_Ioc.mpr ((min_le_right _ _).trans (le_max_of_le_left hs))

omit [Fintype κ] in
theorem Cells.integral (c : Cells T h p) (i : κ × Fin m)
    (hg : Controls T u g) (hi : IntegrableOn u (Icc 0 T))
    (hv : Tendsto u (𝓝[<] (p i).stop) (𝓝 (v i))) :
    |h*v i - ∫ r in c.interval i.1, u r| ≤
      h*(g (c.J i.1).stop - g ((c.J i.1).stop - h)) := by
  let e := (c.J i.1).stop
  have le : e-h ≤ e := sub_le_self _ c.step.le
  have hx := (c.subset i.1 (left_mem_Icc.mpr le)).1
  have hy := (c.subset i.1 (right_mem_Icc.mpr le)).2
  have hp : IntegrableOn (fun _ => v i) (c.interval i.1) :=
    integrableOn_const (by simp [interval])
  have hu := hi.mono_set (Ioc_subset_Icc_self.trans (c.subset i.1))
  have hb : (∫ _ in c.interval i.1, v i) = h*v i := by
    rw [interval,setIntegral_const,volume_real_Ioc,sub_sub_cancel,max_eq_left c.step.le,smul_eq_mul]
  rw [← hb,← integral_sub hp hu,← Real.norm_eq_abs,mul_comm h]
  refine (norm_setIntegral_le_of_norm_le_const (s := c.interval i.1)
    (C := g (c.J i.1).stop - g ((c.J i.1).stop - h)) (by simp [interval]) ?_).trans_eq ?_
  · intro t ht
    rw [Real.norm_eq_abs]
    exact Calibration.variation_left hg hx hy (Ioc_subset_Icc_self ht) (c.inside i) hv
  · rw [interval,volume_real_Ioc,sub_sub_cancel,max_eq_left c.step.le]

theorem Cells.weighted (c : Cells T h p) (hT : 0 ≤ T)
    (hg : Variation T R u) (hi : IntegrableOn u (Icc 0 T))
    (hv : ∀ i, Tendsto u (𝓝[<] (p i).stop) (𝓝 (v i)))
    (hc : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) :
    |(∑ i, w i * (h*v i)) - ∑ i, w i * (∫ r in c.interval i.1, u r)| ≤
      m * (C*h*R) := by
  obtain ⟨f,hf,hr⟩ := hg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_prod_type_right]
  refine (Finset.sum_le_card_nsmul _ _ (C*h*R) ?_).trans_eq (by simp)
  intro j _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((slot_variation c.packed hf.mono hT).trans hr) (mul_nonneg hc c.step.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,mul_assoc C,c.duration]
  exact mul_le_mul (hw _) (c.integral (i,j) hf hi (hv _)) (abs_nonneg _) hc

end SingleControl.ImpulseGeneral
