module
public import SingleControl.Theorems.IntegratedCurlEnergy
import Mathlib.Tactic.Positivity

/-! # Bounds uniform in the viscosity and the length of the interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A uniform bound on the integrated enstrophy, using the lower viscosity. -/
def budget (dom : Domain Ω Γ) (κ E R : ℝ) :=
  (E + κ⁻¹ * Reset.curlConstant dom ^ 2 * R)/κ

theorem budget_nonneg (dom : Domain Ω Γ) (hκ : 0 < κ) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    0 ≤ budget dom κ E R := by
  unfold budget
  positivity

theorem budget_mono (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ)
    (hE : 0 ≤ E) (hR : 0 ≤ R) : budget dom μ E R ≤ budget dom κ E R := by
  unfold budget
  gcongr

theorem enstrophy (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ)
    (hT : 0 < T) (v : EnergyVelocity Ω μ T y G)
    (hg : MemLp G 2 τ) (hy : ‖y‖^2 ≤ E) (hr : cost G 0 T ≤ R) :
    (∫ t in Icc 0 T, ‖curl Ω (v.w t)‖^2) ≤ budget dom κ E R := by
  have hm := hκ.trans_le hμ
  refine le_trans ?_ (budget_mono dom hκ hμ ((sq_nonneg _).trans hy)
    ((cost_nonneg _ _ _).trans hr))
  rw [budget,le_div_iff₀ hm,mul_comm]
  exact (kinetic_bound dom hm hT hg v).trans (add_le_add hy
    (mul_le_mul_of_nonneg_left hr (by positivity)))

theorem exponent (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ)
    (hT : 0 < T) (hH : T ≤ H₀) (v : EnergyVelocity Ω μ T y G)
    (hg : MemLp G 2 τ) (hy : ‖y‖^2 ≤ E) (hr : cost G 0 T ≤ R)
    (K : ℝ) (ht : t ∈ Icc 0 T) :
    Real.exp (∫ r in (0:ℝ)..t, 1 + (4*K^2/κ)*‖v.w r‖^2) ≤
      Real.exp (H₀ + (4*K^2/κ) *
        (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * budget dom κ E R)) := by
  let A := 4*K^2/κ
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : Integrable (fun _ => (1:ℝ)) τ := integrable_const _
  have h₂ : Integrable (fun r => ‖v.w r‖^2) τ := v.energy.integrable_norm_pow (by norm_num)
  have h₃ := h₁.add (h₂.const_mul A)
  rw [Real.exp_le_exp,intervalIntegral.integral_of_le ht.1]
  refine (integral_mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    (Eventually.of_forall fun _ => add_nonneg zero_le_one (mul_nonneg hA (sq_nonneg _))) h₃).trans ?_
  rw [integral_add h₁ (h₂.const_mul A),setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left hT.le,smul_eq_mul,mul_one,integral_const_mul]
  have h := Free.integrated_reconstruction dom.curl_bijective v.energy
  exact add_le_add hH (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (enstrophy dom hκ hμ hT v hg hy hr)
      (sq_nonneg _))) hA)

theorem source_bound (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ)
    (hT : 0 < T) (v : EnergyVelocity Ω μ T y G)
    (hg : MemLp G 2 τ) (hy : ‖y‖^2 ≤ E) (hr : cost G 0 T ≤ R)
    (hf : MemLp F 2 τ) (x : H Ω) (ν : ℝ) :
    ‖x-y‖^2 + (∫ r in (0:ℝ)..T,
      ‖F r-G r‖^2 + (κ/2)⁻¹ * (ν-μ)^2 * ‖curl Ω (v.w r)‖^2) ≤
      (1 + (κ/2)⁻¹ * budget dom κ E R) * (penalty x y F G T + (ν-μ)^2) := by
  have hi : Integrable (fun r => ‖F r-G r‖^2) τ := (hf.sub hg).integrable_norm_pow (by norm_num)
  have hj : Integrable (fun r => ‖curl Ω (v.w r)‖^2) τ :=
    ((curl Ω).comp_memLp' v.energy).integrable_norm_pow (by norm_num)
  rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc,
    integral_add hi (hj.const_mul _),integral_const_mul,← add_assoc]
  let B := (κ/2)⁻¹ * budget dom κ E R
  have hb : 0 ≤ B := mul_nonneg (by positivity) (budget_nonneg dom hκ
    ((sq_nonneg _).trans hy) ((cost_nonneg _ _ _).trans hr))
  have h₁ : 0 ≤ penalty x y F G T := add_nonneg (sq_nonneg _) (cost_nonneg _ _ _)
  have h₂ : (κ/2)⁻¹ * (ν-μ)^2 * (∫ r in Icc 0 T, ‖curl Ω (v.w r)‖^2) ≤ B * (ν-μ)^2 :=
    (mul_le_mul_of_nonneg_left (enstrophy dom hκ hμ hT v hg hy hr)
      (by positivity : 0 ≤ (κ/2)⁻¹ * (ν-μ)^2)).trans_eq (by unfold B; ring)
  have he : ‖x-y‖^2 + (∫ r in Icc 0 T, ‖F r-G r‖^2) = penalty x y F G T := by
    rw [penalty,cost,← integral_Icc_eq_integral_Ioo]
    rfl
  rw [he,add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right (sq_nonneg _))
    (h₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) hb))

end SingleControl.Theorems.IntegratedCurl
