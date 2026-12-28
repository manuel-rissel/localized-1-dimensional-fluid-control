module
public import SingleControl.CalibrationHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The pre-motion mass and post-motion first moment in physical variables -/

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

/-- The left-hand side uses physical depth and the physical Jacobian. -/
theorem rescale_column (v : Field) (κ e s ℓ δ : ℝ) (H : ℝ → ℝ) (hρ : 0 < ρ) :
    (∫ d in Ioo (0:ℝ) δ, (1-κ*d)*H d*v e s d) / ℓ =
      ∫ z in Ioi (0:ℝ), weightedDepth κ ℓ ρ δ H z * actual v e ρ δ s z := by
  let f := (Ioc (0:ℝ) δ).indicator (fun d => (1-κ*d)*H d*v e s d)
  have he := integral_comp_mul_left_Ioi f 0 hρ
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at he
  have hf : (∫ d in Ioi (0:ℝ), f d) = ∫ d in Ioo (0:ℝ) δ, (1-κ*d)*H d*v e s d := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
      integral_Ioc_eq_integral_Ioo]
  rw [← hf,show (∫ d in Ioi (0:ℝ), f d) = ρ * (∫ z in Ioi (0:ℝ), f (ρ*z)) by
    rw [he,mul_div_cancel₀ _ hρ.ne'],← integral_const_mul,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have h₀ : clock e ρ 1 = e := by simp [clock]
  unfold f weightedDepth actual
  by_cases hj : ρ*z ≤ δ
  · have hi : z ∈ Icc 0 (δ/ρ) :=
      ⟨hz.out.le,(le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hj)⟩
    rw [indicator_of_mem (show ρ*z ∈ Ioc 0 δ from ⟨mul_pos hρ hz.out,hj⟩),
      indicator_of_mem hi,indicator_of_mem hi,scaled,h₀]
    ring
  have hi : z ∉ Icc 0 (δ/ρ) :=
    fun hz' => hj ((mul_comm _ _).trans_le ((le_div_iff₀ hρ).mp hz'.2))
  rw [indicator_of_notMem (show ρ*z ∉ Ioc 0 δ from fun h => hj h.2),indicator_of_notMem hi,
    mul_zero,zero_div,zero_mul]

def momentConstant (M B K : ℝ) := 128*scale M*columnConstant B K

theorem Decay.first_moment (h : Decay p B K) (w : Windows L ℓ B q u a) (hK : 0 ≤ K)
    (hδ : δ ≤ 1) (hsmall : ℓ ≤ δ) (hs : ℓ ≤ θ^2)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hv : PassiveSlot g v b (wall a) L e ρ)
    (hh : Heights θ ℓ ρ δ M k (p.model a u 1 s) H) (hκ : |κ| ≤ M) :
    |(∫ d in Ioo (0:ℝ) δ, (1-κ*d)*H d*v e s d) / ℓ -
      k * ∑ i, a i s * p.M₀ (u i)| ≤ momentConstant M B K * θ := by
  have ht := hθ.1
  have hℓ := w.width
  have hρ : 0 < ρ := by rw [hr]; positivity
  have h₁ : ρ ≤ 1 := (hr.trans_le (mul_le_of_le_one_left hℓ.le
    (pow_le_one₀ ht.le hθ.2))).trans (hsmall.trans hδ)
  have hc := h.column w hK (hℓ.trans_le hsmall) hsmall h₁ hs hθ hr hb hv s
  rw [rescale_column _ _ _ _ _ _ _ hρ,← p.mass_model a u s]
  exact hc.weighted (hh.weight hκ hθ hr hℓ hsmall hδ)

def boxDepth (θ ρ ℓ : ℝ) :=
  (Icc (θ*ρ) (ρ/θ)).indicator (fun _ => ℓ)

theorem rectangle_heights (hM : 1 ≤ M) (hθ : 0 < θ) (hℓ : 0 < ℓ) (hρ : 0 < ρ) :
    Heights θ ℓ ρ δ M 1 V (boxDepth θ ρ ℓ) := by
  have hm := zero_le_one.trans hM
  refine ⟨hM,by rwa [abs_one],measurable_const.indicator measurableSet_Icc,?_,?_⟩
  · intro d hd
    have hh := add_nonneg hℓ.le hd.1
    unfold boxDepth
    by_cases hy : d ∈ Icc (θ*ρ) (ρ/θ)
    · rw [indicator_of_mem hy,abs_of_pos hℓ]
      exact (le_add_of_nonneg_right hd.1).trans (le_mul_of_one_le_left hh hM)
    rw [indicator_of_notMem hy,abs_zero]
    exact mul_nonneg hm hh
  intro z hz _
  have hi : ρ*z ∈ Icc (θ*ρ) (ρ/θ) := by
    constructor
    · rw [mul_comm θ]
      exact mul_le_mul_of_nonneg_left hz.1 hρ.le
    exact (mul_le_mul_of_nonneg_left hz.2 hρ.le).trans_eq (by rw [← mul_div_assoc,mul_one])
  rw [boxDepth,indicator_of_mem hi,mul_one,sub_self,abs_zero]
  positivity

theorem Decay.rectangle_mass (h : Decay p B K) (w : Windows L ℓ B q u a)
    (hK : 0 ≤ K) (hδ : δ ≤ 1) (hsmall : ℓ < δ) (hs : ℓ ≤ θ^2)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hr : ρ = θ^6*ℓ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hv : PassiveSlot g v b (wall a) L e ρ) (hM : 1 ≤ M) (hκ : |κ| ≤ M) (s : ℝ) :
    |(∫ d in Icc (θ*ρ) (ρ/θ), (1-κ*d)*v e s d) -
      ∑ i, a i s * p.M₀ (u i)| ≤ momentConstant M B K * θ := by
  have ht := hθ.1
  have hℓ := w.width
  have hρ : 0 < ρ := by rw [hr]; positivity
  have hc := h.first_moment (s := s) w hK hδ hsmall.le hs hθ hr hb hv
    (rectangle_heights hM ht hℓ hρ) hκ
  have hu : ρ/θ ≤ ℓ := by
    rw [div_le_iff₀ ht,hr,mul_comm ℓ]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one ht.le hθ.2 (show 1 ≤ 6 by norm_num)) hℓ.le

  have hsub : Icc (θ*ρ) (ρ/θ) ⊆ Ioo (0:ℝ) δ :=
    fun d hd => ⟨(mul_pos ht hρ).trans_le hd.1,hd.2.trans_lt (hu.trans_lt hsmall)⟩
  have he : (fun d => (1-κ*d)*boxDepth θ ρ ℓ d*v e s d) =
      (Icc (θ*ρ) (ρ/θ)).indicator (fun d => ℓ*((1-κ*d)*v e s d)) := by
    funext d
    unfold boxDepth
    by_cases hd : d ∈ Icc (θ*ρ) (ρ/θ)
    · rw [indicator_of_mem hd,indicator_of_mem hd]
      ring
    rw [indicator_of_notMem hd,indicator_of_notMem hd,mul_zero,zero_mul]
  rw [he,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hsub,
    integral_const_mul,mul_div_cancel_left₀ _ hℓ.ne',one_mul] at hc
  exact hc

end SingleControl.Calibration
