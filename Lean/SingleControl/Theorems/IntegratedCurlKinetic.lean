module
public import SingleControl.Theorems.IntegratedCurlBudget
import Mathlib.Tactic.Positivity

/-! # Uniform stability in the energy space -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}

theorem error_nonneg (x y : H Ω) (F G : ℝ → H Ω) (T ν μ : ℝ) :
    0 ≤ penalty x y F G T + (ν-μ)^2 :=
  add_nonneg (add_nonneg (sq_nonneg _) (cost_nonneg _ _ _)) (sq_nonneg _)

/-- One stability bound over all shorter elapsed intervals and all
viscosities at least κ. Only the reference data need bounds. -/
theorem kinetic (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hκ : 0 < κ) (H₀ : ℝ) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ {T ν μ : ℝ}, 0 < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) → ∀ t ∈ Icc 0 T,
      ‖(u.U-v.U) t‖^2 + κ/2 * (∫ r in Icc 0 t, ‖curl Ω ((u.w-v.w) r)‖^2) ≤
        L * (penalty x y F G T + (ν-μ)^2) := by
  let A := Real.exp (H₀ + (4*K^2/κ) *
    (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * budget dom κ E R))
  let B := 1 + (κ/2)⁻¹ * budget dom κ E R
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := add_nonneg zero_le_one
    (mul_nonneg (by positivity) (budget_nonneg dom hκ hE hR))
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro T ν μ hT hH hν hμ y G v hg hy hr x F u hf t ht
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,mul_assoc A]
  refine (energy_comparison (u := u) (v := v) dom l hκ hν hf hg ht).trans ?_
  exact (mul_le_mul_of_nonneg_left (source_bound dom hκ hμ hT v hg hy hr hf x ν)
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (exponent dom hκ hμ hT hH v hg hy hr K ht)
      (mul_nonneg hB (error_nonneg _ _ _ _ _ _ _)))

/-- The velocity norm in C L² and its integrated H¹ norm, both squared. -/
theorem energy_stability (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {T ν μ : ℝ}, 0 < T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      (⨆ t : Icc (0:ℝ) T, ‖u.U t-v.U t‖^2) + (∫ t in Icc 0 T, ‖u.w t-v.w t‖^2) ≤
        C * (penalty x y F G T + (ν-μ)^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨L,hL,h⟩ := kinetic dom l hκ H₀ hE hR
  let H := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖
  refine ⟨L + H^2 * (L/(κ/2)),by positivity,?_⟩
  intro T ν μ hT hH hν hμ y G v hg hy hr x F u hf
  let : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr hT.le⟩⟩
  have he := h hT hH hν hμ v hg hy hr u hf
  rw [add_mul]
  apply add_le_add
  · refine ciSup_le (fun t => ?_)
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hκ).le (integral_nonneg fun _ => sq_nonneg _))).trans
      (he _ t.property)
  · have hd := (le_add_of_nonneg_left (sq_nonneg _)).trans (he T (right_mem_Icc.mpr hT.le))
    rw [mul_assoc (H^2)]
    refine (Free.integrated_reconstruction dom.curl_bijective (u.energy.sub v.energy)).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hκ),mul_comm]
    exact hd

end SingleControl.Theorems.IntegratedCurl
