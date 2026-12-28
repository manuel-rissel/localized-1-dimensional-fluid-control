module
public import SingleControl.InjectEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform short injection for prescribed wall heat profiles -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

variable {r : ℝ} {f : ℝ → Plane → ℝ}

theorem small_budget (dom : Domain Ω Γ) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1) (B : ℝ) :
    budget dom K (r^2) A (B*Real.sqrt r) ≤ budget dom K 1 A B * Real.sqrt r := by
  have hl := ladyConstant_nonneg
  have hh := factor_nonneg dom
  have he : r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold budget lengthFactor
  rw [Real.sqrt_sq hr.le,Real.sqrt_one]
  calc
    _ ≤ 4*K*(A+factor dom*2)*(B*Real.sqrt r + ladyConstant * Real.sqrt r * 2) := by gcongr
    _ = _ := by ring

theorem tending_zero (C : ℝ) :
    Tendsto (fun r : ℝ => C*Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => C*Real.sqrt r) (𝓝 0) (𝓝 (C*Real.sqrt 0)) :=
    (continuous_const.mul continuous_id.sqrt : Continuous (fun r : ℝ => C*Real.sqrt r)).tendsto _
  rw [Real.sqrt_zero,mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A squared estimate for the difference of the full vorticity from the
wall heat profile. The constants are uniform in the profile, trace, initial
state and external force under the displayed bounds. -/
theorem short_injection (dom : Domain Ω Γ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {x : Scalar Ω} {P : ℝ → Scalar Ω}
      {G F : ℝ → H Ω} {f : ℝ → Plane → ℝ},
      WallPath 1 (r^2) 0 P G f → P 0 = 0 →
      Bounded dom (r^2) A P → Mixed (r^2) (B*Real.sqrt r) P →
      ‖x‖ ≤ 1 → MemLp F 2 (volume.restrict (Icc 0 (r^2))) → work (r^2) F ≤ 1/4 →
      ∃ z H, Vorticity dom (r^2) x F f z H ∧ ∀ t ∈ Icc 0 (r^2),
        ‖z t-P t‖^2 ≤ ‖x‖^2 + 2*(C*Real.sqrt r + work (r^2) F) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let C := budget dom K 1 A B
  refine ⟨C,budget_nonneg dom l.nonneg 1 ha hb,?_⟩
  have h := tending_zero C
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    Ioo_mem_nhdsGT zero_lt_one] with r he hr
  intro x P G F f hp h₀ hu hm hx hf hw
  have hr₀ := hr.1
  have hs := small_budget dom l.nonneg ha hr₀ hr.2.le B
  obtain ⟨J,hj,p,he',hh⟩ := nonlinear_heat dom l (by positivity : 0 < r^2)
    ha (by positivity : 0 ≤ B*Real.sqrt r) hu hm hx hf hw (hs.trans (le_of_lt he))
  refine ⟨P+p.z,G+p.G,assemble dom l hp h₀ hm p hj he',fun t ht => ?_⟩
  rw [Pi.add_apply,add_sub_cancel_left]
  exact (correction_estimate p hj hh ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by norm_num)))

end SingleControl.Injection
