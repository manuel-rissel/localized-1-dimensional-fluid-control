module

public import SingleControl.PulseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness of coefficients with jumps, first step

Replacing two bounded functions of bounded variation by their values
at a time grid gives a direct estimate of their squared L² distance.
The cumulative variation telescopes over the mesh.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory

variable {T B V δ η : ℝ} {u v g f : ℝ → ℝ}

theorem Controls.cell (hg : Controls T u g) (hf : Controls T v f)
    (hu : ∀ t ∈ Icc 0 T, |u t| ≤ B) (hv : ∀ t ∈ Icc 0 T, |v t| ≤ B)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T)
    (hi : IntervalIntegrable (fun t => ‖u t - v t‖^2) volume x y)
    (hη : |u x - v x| ≤ η) :
    (∫ t in x..y, ‖u t - v t‖^2) ≤
      (y-x) * (2*B * ((g y - g x) + (f y - f x) + η)) := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const ?_
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hy' : y ∈ Icc 0 T := ⟨hx.trans hxy,hy⟩
  have h : |u t - v t| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hu t ht') (hv t ht'))
  rw [Real.norm_eq_abs,pow_two]
  apply mul_le_mul h _ (abs_nonneg _) ((abs_nonneg _).trans h)
  have h₁ := (hg x t hx ht.1 ht'.2).trans (sub_le_sub (hg.mono ht' hy' ht.2) le_rfl)
  have h₂ := (hf x t hx ht.1 ht'.2).trans (sub_le_sub (hf.mono ht' hy' ht.2) le_rfl)
  rw [show u t - v t = (u t - u x) + -(v t - v x) + (u x - v x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hη)
  rw [abs_neg]
  exact add_le_add h₁ h₂

theorem grid_difference {N : ℕ} (hT : N * δ = T) (hd : 0 ≤ δ) (hB : 0 ≤ B)
    (hu : ∀ t ∈ Icc 0 T, |u t| ≤ B) (hv : ∀ t ∈ Icc 0 T, |v t| ≤ B)
    (hu' : Variation T V u) (hv' : Variation T V v)
    (hi : IntegrableOn (fun t => ‖u t - v t‖^2) (Icc 0 T))
    (hs : ∀ k : Fin N, |u (k.val * δ) - v (k.val * δ)| ≤ η) :
    (∫ t in Icc 0 T, ‖u t - v t‖^2) ≤
      2*B * (δ * (V+V) + T * η) := by
  obtain ⟨g,hg,hg'⟩ := hu'
  obtain ⟨f,hf,hf'⟩ := hv'
  let x (k : ℕ) := k * δ
  have hm : Monotone x := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd
  have h₀ : x 0 = 0 := by simp [x]
  have hN : x N = T := hT
  have ht : 0 ≤ T := h₀ ▸ hN ▸ hm (Nat.zero_le N)
  have hh (k : ℕ) (hk : k < N) : IntervalIntegrable (fun t => ‖u t - v t‖^2)
      volume (x k) (x (k+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hm (Nat.le_succ k))]
    exact hi.mono_set (Icc_subset_Icc (h₀ ▸ hm (Nat.zero_le k)) (hN ▸ hm hk))
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [h₀,hN] at he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,← he]
  have hb (k : ℕ) (hk : k ∈ Finset.range N) :
      (∫ t in x k..x (k+1), ‖u t - v t‖^2) ≤
        δ * (2*B * ((g (x (k+1)) - g (x k)) + (f (x (k+1)) - f (x k)) + η)) := by
    have hn := Finset.mem_range.mp hk
    have h := hg.cell hf hu hv (h₀ ▸ hm (Nat.zero_le k)) (hm (Nat.le_succ k))
      (hN ▸ hm hn) (hh k hn) (hs ⟨k,hn⟩)
    rwa [show x (k+1) - x k = δ by simp [x,add_mul]] at h
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => g (x k)),Finset.sum_range_sub (fun k => f (x k)),
    h₀,hN,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hg' hf') (le_refl (N*η))) (by positivity : 0 ≤ 2*B)) hd).trans ?_
  rw [← hT]
  exact le_of_eq (by ring)

end SingleControl.Pulse.Cartesian
