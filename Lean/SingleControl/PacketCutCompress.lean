module
public import SingleControl.PacketCutChain
public import SingleControl.PacketCutHamSqueeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A robust first motion

The lift has a larger core than the image of the squeeze. Both Hamiltonians
are fixed before the approximation accuracy is specified.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word

def Box (c l r : ℝ) (z : Pt) : Prop := |z.1| ≤ c ∧ l ≤ z.2 ∧ z.2 ≤ r

theorem compress {c l r θ h ρ : ℝ} (hc : 0 < c) (ha : 2*c < Real.pi)
    (hl : 0 < l) (ht : 0 < θ) (ht' : θ < 1) (hh : 0 < h) (hs : 0 < ρ) (hρ : ρ < h)
    (hθ : θ^2*c < ρ/4) (hr : r/θ^2 < ρ/4) :
    ∃ H L : Ham, Localized H (2*c) (l/4) (2*h) ∧ Localized L (2*c) (l/4) (2*h) ∧
      ∀ ε : ℝ, 0 < ε → ε < l/8 → ε < ρ/8 → ε < c/4 →
      ∀ z : Pt, Box c l r z → ∀ m : ℤ, ∀ y : Pt,
      Result H L (squeezeTime θ) ε (z + turn m) y → dist y ((0,h) + turn m) < ρ := by
  obtain ⟨H,hH,hf⟩ := squeeze ha (show c < 2*c by linarith)
    (show l/4 < l by linarith) hl (show r/θ^2 < 2*h by linarith) ht ht'
  obtain ⟨L,hL,hg⟩ := PacketCut.lift ha (show 3*c/2 < 2*c by linarith)
    (show l/4 < l/2 by linarith) (show ρ/2+h < 2*h by linarith) hh
  refine ⟨H,L,hH,hL,?_⟩
  rintro ε _ hel heρ hec z ⟨hx,hD,hD'⟩ m y ⟨u,v,hu,hv,hd,hy⟩
  rw [(hf z hx hD hD' m u hu.1 hu.2).1] at hv
  let q := v 0 - turn m
  have hq : dist q (squeezed θ z) < ε := by
    rw [← dist_add_right _ _ (turn m),show q + turn m = v 0 from sub_add_cancel _ _]
    exact hv
  have ha' : |(squeezed θ z).1| ≤ θ^2*c := by
    change |θ^2*z.1| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have ht2 : θ^2 ≤ 1 := by nlinarith
  have he : |q.1| ≤ ε + θ^2*c := by
    linarith [(abs_sub_abs_le_abs_sub q.1 (squeezed θ z).1).trans (coords hq.le).1]
  have hs₁ : l ≤ (squeezed θ z).2 :=
    hD.trans (le_div_iff₀ (by positivity : 0 < θ^2) |>.mpr
      (mul_le_of_le_one_right (hl.le.trans hD) ht2))
  have hs₂ : (squeezed θ z).2 < ρ/4 :=
    (div_le_div_of_nonneg_right hD' (sq_nonneg θ)).trans_lt hr
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp (coords hq.le).2
  have hq₃ : l/2 ≤ q.2 := by linarith
  have hq₄ : q.2 ≤ ρ/2 := by linarith
  have hq₅ : |q.1| ≤ 3*c/2 := by
    linarith [mul_le_of_le_one_left hc.le ht2]
  have hb : ‖q‖ ≤ ρ/2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < q.2 by linarith)]
    exact max_le (by linarith) hq₄
  have hg' := (hg q hq₅ hq₃ hq₄ m v (sub_add_cancel _ _).symm hd.2).1
  refine (dist_triangle y (v 1) _).trans_lt ?_
  rw [hg',dist_add_right,dist_add_self_left]
  rw [hg'] at hy
  linarith only [hb,hy,heρ,hs]

end SingleControl.PacketCut
