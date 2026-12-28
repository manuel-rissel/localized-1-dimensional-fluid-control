module
public import SingleControl.CalibrationSamples
public import SingleControl.PulsePrefix
public import SingleControl.PulseDualLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Variation quadrature with pre-jump values -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {Γ Ω : Set Plane} {T a b t x y j h τ V C : ℝ} {u g : ℝ → ℝ}
  {n : ℕ} {p : Fin n → Slot} {v : Fin n → ℝ}

theorem variation_left (hu : Controls T u g)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : t ∈ Icc a b)
    (hx : x ∈ Ioc a b) (hl : Tendsto u (𝓝[<] x) (𝓝 j)) :
    |j-u t| ≤ g b-g a := by
  refine le_of_tendsto ((hl.sub_const _).abs) ?_
  filter_upwards [Ioo_mem_nhdsLT hx.1] with r hr
  have hh (c d : ℝ) (h₁ : c ∈ Icc a b) (h₂ : d ∈ Icc a b) (h₃ : c ≤ d) :
      |u d - u c| ≤ g b-g a := by
    have hs := Icc_subset_Icc ha hb
    exact (hu _ _ (ha.trans h₁.1) h₃ (h₂.2.trans hb)).trans
      (sub_le_sub (hu.mono (hs h₂) (hs (right_mem_Icc.mpr (h₁.1.trans h₁.2))) h₂.2)
        (hu.mono (hs (left_mem_Icc.mpr (h₁.1.trans h₁.2))) (hs h₁) h₁.1))
  have hs : r ∈ Icc a b := ⟨hr.1.le,hr.2.le.trans hx.2⟩
  rcases le_total t r with h|h
  · exact hh _ _ ht hs h
  rw [abs_sub_comm]
  exact hh _ _ hs ht h

theorem cut_left (hl : Tendsto u (𝓝[<] x) (𝓝 j)) (τ : ℝ) :
    Tendsto (cut τ u) (𝓝[<] x) (𝓝 (if x ≤ τ then j else 0)) := by
  by_cases h : x ≤ τ
  · rw [ite_eq_left h]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (indicator_of_mem (show t ∈ Iic τ from (le_of_lt ht).trans h) u).symm
  rw [ite_eq_right h]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (not_le.mp h)] with t ht
  exact (indicator_of_notMem (show t ∉ Iic τ from ht.1.not_ge) u).symm

theorem variation_quadrature (ha : 0 ≤ a) (hb : b ≤ T)
    (hh : 0 < h) (hn : a + n*h = b)
    (hs : ∀ i, (p i).stop ∈ Ioc (a+h*i.val) (a+h*i.val+h))
    (hv : Variation T V u) (hi : IntegrableOn u (Icc 0 T))
    (hl : ∀ i, Tendsto u (𝓝[<] (p i).stop) (𝓝 (v i))) :
    |h * ∑ i, v i - ∫ r in Ioc a b, u r| ≤ h * V := by
  obtain ⟨g,hg,hV⟩ := hv
  let z (k : ℕ) := a+h*k
  have h₀ : z 0 = a := by simp [z]
  have hz : z n = b := by unfold z; rw [mul_comm,hn]
  have hd (k : ℕ) : z (k+1) = z k+h := by simp [z,mul_add,add_assoc]
  have hm : Monotone z := fun i j hij => add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hh.le) _
  have hx (k) : 0 ≤ z k := ha.trans ((h₀.symm).trans_le (hm (Nat.zero_le _)))
  have hy (k) (hk : k ≤ n) : z k ≤ T := (hm hk).trans (hz.trans_le hb)
  have hI (k) (hk : k < n) : IntervalIntegrable u volume (z k) (z (k+1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hm (Nat.le_succ k))).mpr
      (hi.mono_set (Icc_subset_Icc (hx _) (hy _ hk)))
  have he := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n) (a := z)
    (fun i hi => hI i hi)

  have hab : a ≤ b := h₀.symm.trans_le ((hm (Nat.zero_le _)).trans_eq hz)
  rw [h₀,hz,Finset.sum_range,intervalIntegral.integral_of_le hab] at he
  rw [← he,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i : Fin n, (g (z (i.val+1)) - g (z i.val))*h) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    have ht : ‖∫ t in z i.val..z (i.val+1), (v i-u t)‖ ≤
        (g (z (i.val+1)) - g (z i.val)) * |z (i.val+1) - z i.val| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le (hm (Nat.le_succ _))] at ht
      rw [Real.norm_eq_abs]
      refine variation_left hg (hx _) (hy _ i.isLt) (Ioc_subset_Icc_self ht) ?_ (hl i)
      rw [hd]
      exact hs i
    rwa [intervalIntegral.integral_sub intervalIntegrable_const (hI _ i.isLt),
      intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
      show z (i.val+1) - z i.val = h by rw [hd,add_sub_cancel_left],abs_of_pos hh] at ht
  rw [← Finset.sum_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have he := Finset.sum_range_sub (fun i => g (z i)) n
  rw [Finset.sum_range,h₀,hz] at he
  refine he.trans_le (le_trans ?_ hV)
  exact sub_le_sub (hg.mono ⟨ha.trans hab,hb⟩ ⟨ha.trans (hab.trans hb),le_rfl⟩ hb)
    (hg.mono ⟨le_rfl,ha.trans (hab.trans hb)⟩ ⟨ha,hab.trans hb⟩ ha)

end SingleControl.Calibration
