module

public import SingleControl.PulseQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrature up to an arbitrary time

Only the cell containing the cutoff time can contribute a mismatch
between the endpoint indicator and the time indicator inside the cell.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.ListData
open Set Real Filter Topology MeasureTheory

variable {n : ℕ} {h ε x y B : ℝ}

lemma one_crossing (hh : 0 < h) (hB : 0 ≤ B) (τ : ℝ) :
    ∑ i : Fin n, (if x+h*i.val < τ ∧ τ < x+h*i.val+h then B else 0) ≤ B := by
  let P (i : Fin n) := x+h*i.val < τ ∧ τ < x+h*i.val+h
  have hlt (i j : Fin n) (hi : P i) (hj : P j) (hlt : i < j) : False := by
    have hn : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    linarith [hi.2,hj.1,mul_le_mul_of_nonneg_left hn hh.le]
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi]
    intro j _ hji
    apply ite_eq_right
    intro hj
    rcases lt_or_gt_of_ne hji with h'|h'
    · exact hlt _ _ hj hi h'
    · exact hlt _ _ hi hj h'
  · rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (not_exists.mp h i))]
    exact hB

lemma cut_cell {s a b e t τ : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hs : s ∈ Ioc a b) (ht : t ∈ Ioc a b) {v : ℝ}
    (he : |e - v| ≤ ε) (hv : |v| ≤ B) :
    |(if s ≤ τ then e else 0) - (if t ≤ τ then v else 0)| ≤
      ε + (if a < τ ∧ τ < b then B else 0) := by
  by_cases h : s ≤ τ
  · by_cases h' : t ≤ τ
    · rw [ite_eq_left h,ite_eq_left h']
      split_ifs <;> linarith
    · rw [ite_eq_left h,ite_eq_right h',ite_eq_left (show a < τ ∧ τ < b from
        ⟨hs.1.trans_le h,(not_le.mp h').trans_le ht.2⟩),sub_zero]
      have hk := abs_sub_le e v 0
      rw [sub_zero,sub_zero] at hk
      exact hk.trans (add_le_add he hv)
  · by_cases h' : t ≤ τ
    · rw [ite_eq_right h,ite_eq_left h',ite_eq_left (show a < τ ∧ τ < b from
        ⟨ht.1.trans_le h',(not_le.mp h).trans_le hs.2⟩),zero_sub,abs_neg]
      linarith
    · rw [ite_eq_right h,ite_eq_right h',sub_zero,abs_zero]
      split_ifs <;> linarith

theorem cut_quadrature (hh : 0 < h) (hn : x+n*h = y)
    {a s : Fin n → ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hb : ∀ t ∈ Icc x y, |F t| ≤ B)
    (ha : ∀ i : Fin n, ∀ t ∈ interval x h i, |a i/h - F t| ≤ ε)
    (hs : ∀ i, s i ∈ Ioc (x+h*i.val) (x+h*i.val+h)) (τ : ℝ) :
    |(∑ i, if s i ≤ τ then a i else 0) - ∫ t in Ioc x y ∩ Iic τ, F t| ≤
      ε * (y-x) + B*h := by
  let z (k : ℕ) := x+h*k
  have h₀ : z 0 = x := by simp [z]
  have hz : z n = y := by unfold z; rw [mul_comm,hn]
  have hd (k : ℕ) : z (k+1) = z k+h := by simp [z,mul_add,add_assoc]
  have hxy : x ≤ y := by rw [← hn]; exact le_add_of_nonneg_right (by positivity)
  let G := (Iic τ).indicator F
  have hi (k : ℕ) : IntervalIntegrable G volume (z k) (z (k+1)) := by
    rw [hd,intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hh.le)]
    exact (hF.integrableOn_Icc).indicator measurableSet_Iic
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := z)
    (fun k _ => hi k)
  rw [h₀,hz,Finset.sum_range,intervalIntegral.integral_of_le hxy,
    show G = (Iic τ).indicator F from rfl,setIntegral_indicator measurableSet_Iic] at he
  let M (i : Fin n) := if x+h*i.val < τ ∧ τ < x+h*i.val+h then B else 0
  rw [← he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i, (ε+M i)*h) (Finset.sum_le_sum ?_) ?_
  · intro i _
    let c := if s i ≤ τ then a i else 0
    have hu : ‖∫ t in z i.val..z (i.val+1), (c/h - G t)‖ ≤
        (ε+M i) * |z (i.val+1) - z i.val| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [hd,uIoc_of_le (le_add_of_nonneg_right hh.le)] at ht
      have ht' : t ∈ interval x h i := Ioc_subset_Icc_self ht
      have hf := cut_cell (τ := τ) hε hB (hs i) ht (ha i t ht')
        (hb _ (interval_subset hh hn.le i ht'))
      simpa only [Real.norm_eq_abs,G,indicator,mem_Iic,c,ite_div,zero_div] using! hf
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi i.val),
      intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
      show z (i.val+1) - z i.val = h by rw [hd,add_sub_cancel_left],
      abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at hu
    exact hu
  · rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,add_mul]
    exact add_le_add (le_of_eq (by rw [← hn]; ring))
      (mul_le_mul_of_nonneg_right (one_crossing hh hB τ) hh.le)

end SingleControl.Pulse.ListData
