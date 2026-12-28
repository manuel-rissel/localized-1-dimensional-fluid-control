module
public import SingleControl.WavePacketTranslated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded representatives of all lifted initial points -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Real Set
open scoped ContDiff

variable {d R κ T : ℝ} {H : Ham}

def turn (m : ℤ) : ℝ × ℝ := (m * (2 * π),0)

theorem field_turn (h : Smooth H) (hp : Function.Periodic H (2*π))
    (z : ℝ × ℝ) (m : ℤ) : field H (z + turn m) = field H z := by
  have ht : Function.Periodic (fun x => field H (x,z.2)) (2*π) := by
    intro x
    have hk : Function.Periodic (dd H) (2*π) := row_periodic hp 1
    simp only [field,hk x,dx_periodic h hp x]
  rw [show z + turn m = (z.1 + m * (2 * π),z.2) by ext <;> simp [turn]]
  exact ht.int_mul m z.1

/-- The target orbit is stationary above R. Translate any such far
initial depth to R+1. This uses parameters in (0,1], however deep the start. -/
theorem center_initial (hr : 0 < R) (hk : 0 < κ) (z : ℝ × ℝ) (hz : κ ≤ z.2) :
    ∃ (m : ℤ) (q : ℝ) (x : ℝ × ℝ), 0 < q ∧ q ≤ 1 ∧
      x + offset q + turn m = z ∧ ‖x‖ ≤ max (2*π) (R+1) ∧
      ((q = 1 ∧ κ ≤ x.2) ∨ x.2 = R+1) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos two_pos pi_pos) z.1 0
  rw [zero_add] at hm
  simp only [zsmul_eq_mul] at hm
  let a := z.1 - (m:ℝ)*(2*π)
  have ha : ‖a‖ ≤ 2*π := by
    rw [Real.norm_eq_abs,abs_of_nonneg hm.1]
    exact hm.2.le
  rcases le_or_gt z.2 (R+1) with h|h
  · refine ⟨m,1,(a,z.2),zero_lt_one,le_rfl,?_,?_,Or.inl ⟨rfl,hz⟩⟩
    · ext <;> simp [offset,turn,a]
    · rw [Prod.norm_def,Real.norm_eq_abs z.2,abs_of_pos (hk.trans_le hz)]
      exact max_le_max ha h
  · let q := exp ((R+1-z.2)/2)
    have hq : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
    refine ⟨m,q,(a,R+1),exp_pos _,hq,?_,?_,Or.inr rfl⟩
    · have he : log (q^2) = R+1-z.2 := by rw [log_pow,log_exp]; push_cast; ring
      ext <;> simp [offset,turn,a,he]
    · rw [Prod.norm_def,Real.norm_eq_abs (R+1),abs_of_pos (by positivity)]
      exact max_le_max ha le_rfl

/-- For a bounded time and bounded speed all initial points, including
arbitrarily deep ones, are covered by one bounded set of representatives.
The first differential equation uses the translated field, the second the
actual one on the lift. -/
theorem centered_paths (h : Smooth H) (hp : Function.Periodic H (2 * π))
    (hd : 0 < d) (hr : d < R) (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0)
    (hk : 0 < κ) (T A : ℝ) (ht : 0 < T) (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ c : ℝ, |c| ≤ A → ∀ z : ℝ × ℝ, κ ≤ z.2 →
      ∃ (m : ℤ) (q : ℝ) (u : ℝ → ℝ × ℝ), 0 < q ∧ q ≤ 1 ∧
        u 0 + offset q + turn m = z ∧
        (∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ B) ∧
        (∀ t, min κ d ≤ (u t).2) ∧
        (∀ t, HasDerivAt u (c • field H (u t + offset q)) t) ∧
        ∀ t, HasDerivAt (fun s => u s + offset q + turn m)
          (c • field H (u t + offset q + turn m)) t := by
  obtain ⟨M,hm,hM⟩ := target_path h hp hd hr hz
  let L := max (2*π) (R+1)
  have hl : 0 < L := lt_max_of_lt_left (by positivity)
  refine ⟨L + T*A*M,by positivity,?_⟩
  intro c hc z hκ
  obtain ⟨m,q,x,hq,hq',he,hx,hx'⟩ := center_initial (hd.trans hr) hk z hκ
  have ex : ∃ u : ℝ → ℝ × ℝ, u 0 = x ∧
      (∀ t ∈ Icc (0:ℝ) T, ‖u t‖ ≤ L + T*A*M) ∧ (∀ t, min κ d ≤ (u t).2) ∧
      (∀ t, HasDerivAt u (c • field H (u t + offset q)) t) := by
    rcases hx' with ⟨rfl,hxκ⟩|hxR
    · obtain ⟨u,h₀,hu,hc',hb⟩ := hM c x
      refine ⟨u,h₀,?_,fun s => le_trans ?_ (hc' s),?_⟩
      · intro t ht'
        apply (hb t).trans
        rw [abs_of_nonneg ht'.1]
        exact add_le_add hx (mul_le_mul_of_nonneg_right
          (mul_le_mul ht'.2 hc (abs_nonneg _) ht.le) hm)
      · rw [min_comm]
        exact min_le_min le_rfl hxκ
      · have h₁ : offset 1 = 0 := by simp [offset]
        simpa only [h₁,add_zero] using hu
    · have hoff : 0 ≤ (offset q).2 := by
        exact neg_nonneg.mpr (log_nonpos (sq_nonneg q) (by nlinarith))
      have ho : field H (x + offset q) = 0 :=
        field_off_band hz (Or.inr (by rw [Prod.snd_add,hxR]; linarith))
      refine ⟨fun _ => x,rfl,fun _ _ => hx.trans (le_add_of_nonneg_right (by positivity)),
        fun _ => (min_le_right _ _).trans (by linarith),?_⟩
      intro t
      rw [ho,smul_zero]
      exact hasDerivAt_const t x
  obtain ⟨u,h₀,hb,hmin,hu⟩ := ex
  refine ⟨m,q,u,hq,hq',by rw [h₀,he],hb,hmin,hu,?_⟩
  intro t
  rw [field_turn h hp]
  exact ((hu t).add_const (offset q)).add_const (turn m)

end SingleControl.WavePacket.Word
