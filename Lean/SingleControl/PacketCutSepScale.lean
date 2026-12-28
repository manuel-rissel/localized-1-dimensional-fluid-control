module
public import SingleControl.PacketCutSep
import Mathlib.Tactic.Linarith

/-! # Common small scales for the patch, the cuts and the separation margins -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Filter
open scoped Topology

structure Scale (c l R a m d r M θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ < 1
  patch : θ*d < c
  low : θ*d < 1/4
  high : θ*M < 1/4
  width : θ^2*c < (θ*r/16)/4
  height : R*θ^5/θ^2 < (θ*r/16)/4
  cut : R*θ^5 < a*θ*m/4
  thin : l*θ^7 < R*θ^5
  clear : l*θ^7 < θ*r/16

theorem scales {c l R a m d r M : ℝ} (hc : 0 < c) (hl : 0 < l) (hR : 0 < R)
    (ha : 0 < a) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r) (hM : 0 < M) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), Scale c l R a m d r M θ := by
  have ev (f : ℝ → ℝ) (hf : Continuous f) {b : ℝ} (hfb : f 0 < b) :
      ∀ᶠ θ in 𝓝[>] (0:ℝ), f θ < b :=
    (hf.continuousAt.eventually_lt continuousAt_const hfb).filter_mono nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ θ in 𝓝[>] (0:ℝ), 0 < θ from self_mem_nhdsWithin,
    ev (fun θ => θ*(1+l+d+M)) (by fun_prop) (b := 1) (by norm_num),
    ev (fun θ => θ*d) (by fun_prop) (b := c) (by simpa),
    ev (fun θ => θ*d) (by fun_prop) (b := 1/4) (by norm_num),
    ev (fun θ => θ*M) (by fun_prop) (b := 1/4) (by norm_num),
    ev (fun θ => θ*c) (by fun_prop) (b := r/16/4) (by simp; positivity),
    ev (fun θ => R*θ^2) (by fun_prop) (b := r/16/4) (by simp; positivity),
    ev (fun θ => R*θ^4) (by fun_prop) (b := a*m/4) (by simp; positivity),
    ev (fun θ => l*θ^2) (by fun_prop) (b := R) (by simpa),
    ev (fun θ => l*θ^6) (by fun_prop) (b := r/16) (by simp; positivity)]
    with θ hθ hs hp ho hh hw hv hk ht he
  have hs₁ : θ < 1 := (le_mul_of_one_le_right hθ.le (by linarith [hl,hd,hM] : 1 ≤ 1+l+d+M)).trans_lt hs
  refine ⟨hθ,hs₁,hp,ho,hh,?_,?_,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hw hθ]
  · rw [div_lt_iff₀ (by positivity : 0 < θ^2)]
    linarith only [mul_lt_mul_of_pos_left hv (by positivity : 0 < θ^3)]
  · linarith only [mul_lt_mul_of_pos_left hk hθ]
  · linarith only [mul_lt_mul_of_pos_left ht (by positivity : 0 < θ^5)]
  · linarith only [mul_lt_mul_of_pos_left he hθ]

end SingleControl.PacketCut
