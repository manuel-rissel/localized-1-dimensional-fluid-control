module
public import SingleControl.CalibrationColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Jacobian and survivor height estimates in the normal coordinate -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

/-- The actual normal depth after transport, assigning zero to a lost
point. The selected level k is the reciprocal slope or zero. -/
structure Heights (θ ℓ ρ δ M k : ℝ) (V H : ℝ → ℝ) : Prop where
  one : 1 ≤ M
  kept : |k| ≤ M
  measured : Measurable H
  move : ∀ d ∈ Icc 0 δ, |H d| ≤ M*(ℓ+d)
  rect : ∀ z ∈ Icc θ (1/θ), V z ≠ 0 → |H (ρ*z)-ℓ*k| ≤ M*θ*ℓ

def weightedDepth (κ ℓ ρ δ : ℝ) (H : ℝ → ℝ) : ℝ → ℝ :=
  (Icc 0 (δ/ρ)).indicator (fun z => (1-κ*(ρ*z))*(H (ρ*z)/ℓ))

def scale (M : ℝ) := 2*(1+M)*M

theorem scale_nn (hM : 1 ≤ M) : 0 ≤ scale M := by
  unfold scale
  have : 0 ≤ M := zero_le_one.trans hM
  positivity

theorem in_box (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ) (hℓ : 0 < ℓ) (h₁ : ℓ ≤ 1)
    (hz : z ∈ Ioc 0 (1/θ)) : ρ*z ≤ ℓ ∧ ρ*z ≤ θ := by
  have ht := hθ.1
  have hd : ρ*z ≤ θ^5 * ℓ := by
    rw [hr]
    refine (mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ θ^6*ℓ by positivity)).trans_eq ?_
    field_simp
  exact ⟨hd.trans (mul_le_of_le_one_left hℓ.le (pow_le_one₀ ht.le hθ.2)),
    hd.trans ((mul_le_of_le_one_right (by positivity) h₁).trans
      (by simpa using pow_le_pow_of_le_one ht.le hθ.2 (show 1 ≤ 5 by norm_num)))⟩

theorem Heights.weight (h : Heights θ ℓ ρ δ M k V H) (hκ : |κ| ≤ M)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ) (hℓ : 0 < ℓ)
    (hsmall : ℓ ≤ δ) (hδ : δ ≤ 1) :
    Weight θ (scale M) k V (weightedDepth κ ℓ ρ δ H) := by
  have ht := hθ.1
  have hρ : 0 < ρ := by rw [hr]; positivity
  have hm := h.one
  have hM : 0 ≤ M := zero_le_one.trans hm
  have h₀ : ρ ≤ ℓ := hr.trans_le (mul_le_of_le_one_left hℓ.le
    (pow_le_one₀ ht.le hθ.2))
  have hj (z : ℝ) (hz : z ∈ Icc 0 (δ/ρ)) : ρ*z ∈ Icc 0 δ := by
    refine ⟨mul_nonneg hρ.le hz.1,?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hρ).mp hz.2
  have hJ (z : ℝ) (hz : z ∈ Icc 0 (δ/ρ)) : |1-κ*(ρ*z)| ≤ 1+M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg (hj z hz).1]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hκ (hj z hz).1).trans
      (mul_le_of_le_one_right hM ((hj z hz).2.trans hδ)))
  have hD (z : ℝ) (hz : z ∈ Icc 0 (δ/ρ)) (hy : ρ*z ≤ ℓ) :
      |H (ρ*z)/ℓ| ≤ 2*M := by
    rw [abs_div,abs_of_pos hℓ,div_le_iff₀ hℓ]
    exact (h.move _ (hj z hz)).trans (by nlinarith [mul_le_mul_of_nonneg_left hy hM])
  have hd : 1/θ ≤ δ/ρ := depth_valid hℓ hsmall hθ hr
  refine ⟨scale_nn hm,?_,?_,?_,?_,?_⟩

  · unfold weightedDepth
    exact ((measurable_const.sub (measurable_const.mul (measurable_const.mul measurable_id))).mul
      ((h.measured.comp (measurable_const.mul measurable_id)).div_const ℓ)).indicator measurableSet_Icc
  · exact h.kept.trans (show M ≤ scale M by unfold scale; nlinarith)
  · intro z hz
    unfold weightedDepth
    by_cases hp : z ∈ Icc 0 (δ/ρ)
    · rw [indicator_of_mem hp,abs_mul]
      have he : |H (ρ*z)/ℓ| ≤ M*(1+z) := by
        rw [abs_div,abs_of_pos hℓ,div_le_iff₀ hℓ]
        refine (h.move _ (hj z hp)).trans ?_
        rw [mul_assoc M]
        apply mul_le_mul_of_nonneg_left _ hM
        linarith [mul_le_mul_of_nonneg_right h₀ hz.le]
      refine (mul_le_mul (hJ z hp) he (abs_nonneg _) (by positivity)).trans ?_
      unfold scale
      linarith [show 0 ≤ (1+M)*M*(1+z) by positivity]
    rw [indicator_of_notMem hp,abs_zero]
    exact mul_nonneg (scale_nn hm) (by positivity)
  · intro z hz
    have hp : z ∈ Icc 0 (δ/ρ) := ⟨hz.1.le,hz.2.trans hd⟩
    rw [weightedDepth,indicator_of_mem hp,abs_mul]
    exact (mul_le_mul (hJ z hp) (hD z hp (in_box hθ hr hℓ (hsmall.trans hδ) hz).1)
      (abs_nonneg _) (by positivity)).trans_eq (by unfold scale; ring)
  intro z hz hv
  have hz' : z ∈ Ioc 0 (1/θ) := ⟨ht.trans_le hz.1,hz.2⟩
  have hp : z ∈ Icc 0 (δ/ρ) := ⟨hz'.1.le,hz.2.trans hd⟩
  have hi := in_box hθ hr hℓ (hsmall.trans hδ) hz'

  have hk : |κ*(ρ*z)| ≤ M*θ := by
    rw [abs_mul,abs_of_nonneg (hj z hp).1]
    exact mul_le_mul hκ hi.2 (hj z hp).1 hM
  have hh : |H (ρ*z)/ℓ - k| ≤ M*θ := by
    rw [div_sub' hℓ.ne',abs_div,abs_of_pos hℓ,div_le_iff₀ hℓ]
    exact h.rect z hz hv
  rw [weightedDepth,indicator_of_mem hp,show (1-κ*(ρ*z))*(H (ρ*z)/ℓ)-k =
    (H (ρ*z)/ℓ-k) - κ*(ρ*z)*(H (ρ*z)/ℓ) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hh (mul_le_mul hk (hD z hp hi.1) (abs_nonneg _) (by positivity))).trans ?_
  unfold scale
  linarith only [mul_nonneg hM ht.le]

end SingleControl.Calibration
