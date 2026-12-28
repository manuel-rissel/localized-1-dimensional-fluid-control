module
public import SingleControl.Theorems.SmoothingEnergy
import Mathlib.Tactic.Positivity

/-! # A uniform H¹ stability estimate from varying energy data -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "J" => Ioo (T/2) T


theorem uniform_difference (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hT : 0 < T) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω}, MemLp G 2 τ → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ p : EnergyVelocity Ω ν T y G, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ u : EnergyVelocity Ω ν T x F,
      Free.Difference J C (penalty x y F G T) (u.w-p.w) (reference p) := by
  obtain ⟨L,hL,hl⟩ := exponent dom hν hT K E R
  obtain ⟨M,hM,hm⟩ := delayed_four dom hν hT hE hR
  refine ⟨max L M + ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * (L/ν),
    by positivity,?_⟩
  intro y G hg hy hr p x F hf u
  have he : 0 ≤ penalty x y F G T := add_nonneg (sq_nonneg _) (cost_nonneg _ _ _)
  have hj : J ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (half_pos hT).le)
  refine u.general_difference p hT.le hν hj ?_ dom.curl_bijective
    (reference_mem p dom hν hT hg) hM hL he (hm hg hy hr p)
  intro t ht
  have h := u.forced_stability p dom l hν hf hg t ht
  rw [show penalty x y F G T = ‖x-y‖^2 + ∫ r in (0:ℝ)..T, ‖F r-G r‖^2 from
      congrArg (‖x-y‖^2 + ·) (cost_eq hT.le (F-G))] at he ⊢
  exact h.trans (mul_le_mul_of_nonneg_right (hl hg hy hr p t ht) he)

/-- The Lipschitz constant precedes both initial states and both forces.
Only the reference state and its force need lie in bounded balls. -/
theorem strong_endpoint (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {y : H Ω} {G : ℝ → H Ω}, MemLp G 2 τ → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ p : EnergyVelocity Ω ν T y G, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ (u : EnergyVelocity Ω ν T x F) (v w : X Ω), val Ω v = u.U T → val Ω w = p.U T →
        ‖curl Ω v - curl Ω w‖^2 ≤ C * penalty x y F G T := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨C,hC,hc⟩ := uniform_difference dom l hν hT hE hR
  let L := LocalizedBoundary.curlConstant Ω K ν * (1+C+C^2)
  have hL : 0 ≤ L := mul_nonneg (curlConstant_nonneg Ω K ν) (by positivity)
  have ht := sub_pos.mpr (half_lt_self hT)
  refine ⟨(‖curl Ω‖^2 * C) / (T - T/2) + L,by positivity,?_⟩
  intro y G hg hy hr p x F hf u v w hv hw
  have hd := hc hg hy hr p hf u
  have h := delayed_difference u p dom l hν hT hf hg hv hw hd
  have he : ∀ᵐ s ∂volume.restrict J, ‖curl Ω v - curl Ω w‖^2 - L * penalty x y F G T ≤
      ‖curl Ω‖^2 * ‖(u.w-p.w) s‖^2 := by
    filter_upwards [h] with s hs
    exact (sub_le_iff_le_add.mpr hs).trans (Free.curl_sq_le _)
  have hi := integral_mono_ae (integrable_const _) (hd.d_int.const_mul _) he
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left ht.le,smul_eq_mul,integral_const_mul] at hi
  rw [add_mul,← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm, mul_assoc (‖curl Ω‖^2)]
  exact hi.trans (mul_le_mul_of_nonneg_left hd.d_energy (sq_nonneg _))

end SingleControl.Theorems.Smoothing
