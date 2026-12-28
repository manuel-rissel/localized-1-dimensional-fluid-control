module
public import SingleControl.Theorems.IntegratedCurlUniform
import Mathlib.Tactic.Positivity

/-! # A simultaneous restart time for the two solutions -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν μ κ K T s a b t E R C H₀ d : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω μ T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The set where the integrand does not exceed its average has positive
measure. We also require the two energy representatives there. -/
theorem good_time (hd : 0 < d) (ht : d ≤ T)
    (u : EnergyVelocity Ω ν T x F) (v : EnergyVelocity Ω μ T y G)
    (h : (∫ r in Icc 0 T, ‖curl Ω ((u.w-v.w) r)‖^2) ≤ C) :
    ∃ s ∈ Ioo (d/2) d, val Ω (u.w s) = u.U s ∧ val Ω (v.w s) = v.U s ∧
      ‖curl Ω (u.w s)-curl Ω (v.w s)‖^2 ≤ (d-d/2)⁻¹ * C := by
  let f := fun r => ‖curl Ω ((u.w-v.w) r)‖^2
  let J := Ioo (d/2) d
  have hδ := sub_pos.mpr (half_lt_self hd)
  have hs : J ⊆ Icc 0 T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (half_pos hd).le ht)
  have hμ : volume J ≠ 0 := by
    rw [Real.volume_Ioo,ENNReal.ofReal_ne_zero_iff]
    exact hδ
  have hν : volume J ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hi : Integrable f τ :=
    ((curl Ω).comp_memLp' (u.energy.sub v.energy)).integrable_norm_pow (by norm_num)
  have hj : IntegrableOn f J := hi.mono_measure (Measure.restrict_mono_set _ hs)
  have he : (∫ r in J, f r) ≤ C :=
    (integral_mono_measure (Measure.restrict_mono_set _ hs)
      (Eventually.of_forall fun _ => sq_nonneg _) hi).trans h
  have hp := measure_le_setAverage_pos hμ hν hj
  have hk : {r ∈ J | f r ≤ ⨍ t in J, f t} ⊆ Icc 0 T := fun _ h => hs h.1
  obtain ⟨s,⟨hs,hf⟩,hu,hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae_restrict_of_subset hk (u.agrees.and v.agrees))
  rw [setAverage_eq,Real.volume_real_Ioo,max_eq_left hδ.le,smul_eq_mul] at hf
  refine ⟨s,hs,hu.symm,hv.symm,?_⟩
  rw [← map_sub]
  exact hf.trans (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le))

/-- On the second half of the initial delay the enstrophy is uniformly
bounded for each solution with bounded reference data. -/
theorem restart_ball (dom : Domain Ω Γ) (hκ : 0 < κ) (hμ : κ ≤ μ)
    (hd : 0 < d) (ht : d ≤ T) (hs : s ∈ Ioo (d/2) d)
    (v : EnergyVelocity Ω μ T y G) (hg : MemLp G 2 τ)
    (hy : ‖y‖^2 ≤ E) (hr : cost G 0 T ≤ R) {j : X Ω} (hj : val Ω j = v.U s) :
    ‖curl Ω j‖^2 ≤ budget dom κ E R / (d/2) + κ⁻¹ * R := by
  have hE := (sq_nonneg _).trans hy
  have hR := (cost_nonneg _ _ _).trans hr
  have hp := hκ.trans_le hμ
  have h₀ := half_pos hd
  have hs₀ := h₀.trans hs.1
  refine (Smoothing.budget_at dom hp hs₀ (hs.2.le.trans ht) hg hy hr v hj).trans ?_
  refine add_le_add ((div_le_div_of_nonneg_right (budget_mono dom hκ hμ hE hR) hs₀.le).trans
    (div_le_div_of_nonneg_left (budget_nonneg dom hκ hE hR) h₀ hs.1.le)) ?_
  gcongr

theorem selection (dom : Domain Ω Γ) (hκ : 0 < κ) (H₀ : ℝ)
    (hd : 0 < d) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ {T ν μ : ℝ}, d ≤ T → T ≤ H₀ → κ ≤ ν → κ ≤ μ →
      ∀ {y : H Ω} {G : ℝ → H Ω} (v : EnergyVelocity Ω μ T y G),
      MemLp G 2 (volume.restrict (Icc 0 T)) → ‖y‖^2 ≤ E → cost G 0 T ≤ R →
      ∀ {x : H Ω} {F : ℝ → H Ω} (u : EnergyVelocity Ω ν T x F),
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∃ s ∈ Ioo (d/2) d, val Ω (u.w s) = u.U s ∧ val Ω (v.w s) = v.U s ∧
        ‖curl Ω (v.w s)‖^2 ≤ B ∧ ‖curl Ω (u.w s)-curl Ω (v.w s)‖^2 ≤
          C * (penalty x y F G T + (ν-μ)^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨L,hL,h⟩ := kinetic dom l hκ H₀ hE hR
  have hb := budget_nonneg dom hκ hE hR
  have hδ := sub_pos.mpr (half_lt_self hd)
  refine ⟨budget dom κ E R/(d/2) + κ⁻¹ * R,by positivity,
    (d-d/2)⁻¹ * (L/(κ/2)),by positivity,?_⟩
  intro T ν μ ht hH hν hμ y G v hg hy hr x F u hf
  have hT := hd.trans_le ht
  have h₁ := h hT hH hν hμ v hg hy hr u hf T (right_mem_Icc.mpr hT.le)
  have h₂ : (∫ r in Icc 0 T, ‖curl Ω ((u.w-v.w) r)‖^2) ≤
      (L/(κ/2)) * (penalty x y F G T + (ν-μ)^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hκ),mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h₁
  obtain ⟨s,hs,hu,hv,he⟩ := good_time hd ht u v h₂
  refine ⟨s,hs,hu,hv,restart_ball dom hκ hμ hd ht hs v hg hy hr hv,?_⟩
  exact he.trans_eq (mul_assoc _ _ _).symm

end SingleControl.Theorems.IntegratedCurl
