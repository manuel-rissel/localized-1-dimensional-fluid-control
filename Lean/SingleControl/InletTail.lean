module
public import SingleControl.FrontLeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inlet tail before and after multiplication by the control amplitude -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ A : Set Plane} {F : Plane → ℝ} {s q κ σ k M : ℝ}
local notation "μ" => volume.restrict Ω

theorem polynomial_tail (hκ : 0 < κ) (hσ : 0 < σ) (hk : 2 ≤ contraction*k) :
    Real.exp (-((contraction*(k*σ))^2/(2*κ))) ≤ (κ/σ^2)^2 := by
  let r := (contraction*(k*σ))^2/(4*κ)
  have he : σ^2/κ ≤ Real.exp r := by
    apply le_trans _ (Real.add_one_le_exp r)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    unfold r
    rw [← mul_assoc]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hk 2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg σ)]
  have hi := one_div_le_one_div_of_le (by positivity) he
  rw [one_div,one_div,inv_div] at hi
  rw [show -((contraction*(k*σ))^2/(2*κ)) = -r + -r by unfold r; ring,
    Real.exp_add,Real.exp_neg,← sq]
  exact pow_le_pow_left₀ (by positivity) hi _

theorem strong_tail (dom : Domain Ω Γ) (hf : ∀ y ∈ frontier Ω, F y ≠ 0 → y ∈ A)
    {D : Drift Ω} {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {e : ℝ → ℝ}
    (hM : 0 ≤ M) (hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, |incoming F s x| ≤ M)
    (hκ : 0 < κ) (hz : WallPath κ 1 D z W (incoming F)) (h₀ : z 0 = 0)
    (hn : NearDrift D 0 e 1 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : 2 ≤ contraction*k) (hbudget : accumulated e s ≤ contraction*(k*σ))
    (hσ : σ ∈ Ioc (0:ℝ) 1) (hscale : κ ≤ σ^4) :
    ∀ᵐ x ∂μ, k*σ < infDist x A →
      |z s x| ≤ 2*M * (κ/σ^2)^2 ∧ σ/κ * |z s x| ≤ 2*M * κ/σ^3 := by
  have hp := hσ.1
  have hk' : 0 < k := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hk) contraction_pos.le
  have h₁ : 2*κ ≤ (contraction*(k*σ))^2 := by
    rw [← mul_assoc,mul_pow]
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hk 2
    have hv : σ^2 ≤ 1 := pow_le_one₀ hp.le hσ.2
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg σ),
      mul_le_mul_of_nonneg_right hv (sq_nonneg σ)]
  filter_upwards [leak dom hf hM hm hκ hz h₀ hn hs
    (mul_pos hk' hp) hbudget h₁] with x hx
  intro hdist
  have h := (hx hdist).trans (mul_le_mul_of_nonneg_left
    (polynomial_tail hκ hp hk) (by positivity))
  exact ⟨h,(mul_le_mul_of_nonneg_left h
    (show 0 ≤ σ / κ by positivity)).trans_eq (by field_simp)⟩

theorem tail_cube (hM : 0 ≤ M) (hσ : 0 < σ) (hMσ : 2*M*σ ≤ 1) (hκ : 0 < κ)
    (hscale : κ ≤ σ^4) : 2*M * (κ/σ^2)^2 ≤ σ^3 := by
  have hh : κ/σ^2 ≤ σ^2 := by rw [div_le_iff₀ (by positivity)]; linarith
  calc
    _ ≤ 2*M * (σ^2)^2 := by gcongr
    _ = 2*M*σ*σ^3 := by ring
    _ ≤ σ^3 := mul_le_of_le_one_left (by positivity) hMσ

end SingleControl.Reversal
