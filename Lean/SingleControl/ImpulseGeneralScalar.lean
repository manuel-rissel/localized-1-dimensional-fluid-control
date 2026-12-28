module
public import SingleControl.ImpulseGeneralCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Truncation of a sum of per-cell moments -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
variable {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {T h t R ε : ℝ} {b : κ × Fin m → ℝ} {d : κ → ℝ}


open scoped Classical
omit [Fintype κ] in
theorem Cells.prefix_one (c : Cells T h p) (i : κ) (t : ℝ)
    (hε : 0 ≤ ε) (hb : ∀ j, |b j| ≤ R*h)
    (he : |(∑ k, b (i,k)) - h*d i| ≤ ε*h) :
    |(∑ k, if (p (i,k)).stop ≤ t then b (i,k) else 0) -
      ∫ _ in c.interval i ∩ Iic t, d i| ≤
      ε*h + (if t ∈ c.interval i then 2*(m*(R*h)) else 0) := by
  have hn := mul_nonneg hε c.step.le
  have hs (k : Fin m) : (p (i,k)).stop ∈ Ioc ((c.J i).stop-h) (c.J i).stop :=
    c.inside (i,k)
  by_cases h₁ : (c.J i).stop ≤ t
  · have hu : c.interval i ⊆ Iic t := fun _ h => h.2.trans h₁
    rw [inter_eq_self_of_subset_left hu,interval,setIntegral_const,volume_real_Ioc,
      sub_sub_cancel,max_eq_left c.step.le,smul_eq_mul]
    have hw (k) := (hs k).2.trans h₁
    simp only [ite_eq_left,hw]
    refine he.trans (le_add_of_nonneg_right ?_)
    split_ifs
    · by_cases hm : m = 0
      · simp [hm]
      have := (abs_nonneg _).trans (hb (i,⟨0,Nat.pos_of_ne_zero hm⟩))
      positivity
    · exact le_rfl
  by_cases h₂ : t ≤ (c.J i).stop - h
  · have hu : c.interval i ∩ Iic t = ∅ :=
      eq_empty_of_forall_notMem (fun x hx => (hx.1.1.not_ge (hx.2.trans h₂)))
    have hv : t ∉ c.interval i := fun ht => ht.1.not_ge h₂
    have hw (k) : ¬ (p (i,k)).stop ≤ t := (h₂.trans_lt (hs k).1).not_ge
    simp only [hu,hv,ite_false,hw,setIntegral_empty,Finset.sum_const_zero,sub_zero,
      abs_zero,add_zero]
    exact hn
  have ht : t ∈ c.interval i := ⟨lt_of_not_ge h₂,(lt_of_not_ge h₁).le⟩
  have hu : c.interval i ∩ Iic t = Ioc ((c.J i).stop - h) t :=
    Set.ext fun r => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
  have hs' : |h*d i| ≤ m*(R*h)+ε*h := by
    have hx : |∑ k, b (i,k)| ≤ m*(R*h) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (R*h) (fun k _ => hb (i,k))).trans_eq (by simp))
    simpa only [sub_sub_cancel] using
      (abs_sub (∑ k, b (i,k)) ((∑ k, b (i,k)) - h*d i)).trans (add_le_add hx he)
  rw [ite_eq_left ht,hu,setIntegral_const,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.1.le),smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  have hr : |∑ k, if (p (i,k)).stop ≤ t then b (i,k) else 0| ≤ m*(R*h) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (R*h) ?_).trans_eq (by simp))
    intro k _
    split_ifs
    · exact hb _
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hb (i,k))
  have hx : |(t-((c.J i).stop-h))*d i| ≤ |h*d i| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1.le),abs_of_pos c.step]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _)
  linarith

theorem Cells.prefix (c : Cells T h p) (hT : 0 ≤ T) (t : ℝ)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hb : ∀ j, |b j| ≤ R*h)
    (he : ∀ i, |(∑ k, b (i,k)) - h*d i| ≤ ε*h) :
    |(∑ j, if (p j).stop ≤ t then b j else 0) -
      ∑ i, ∫ _ in c.interval i ∩ Iic t, d i| ≤ ε*T + 2*(m*(R*h)) := by
  classical
  rw [Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => c.prefix_one i t hε hb (he i)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hε) ?_
  · simpa only [id_eq,c.duration,sub_sub_cancel,sub_zero] using
      slot_variation c.packed (monotone_id.monotoneOn _) hT
  have hu : (Finset.univ.filter fun i => t ∈ c.interval i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hn
    exact Set.disjoint_left.mp (c.disjoint hn) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by have := c.step; positivity) (by exact_mod_cast hu)

end SingleControl.ImpulseGeneral
