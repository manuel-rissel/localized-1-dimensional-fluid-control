module

public import Boundary.CurlDifference

/-!
# Enstrophy up to the observation time

Only the work of the force up to time t enters the enstrophy estimate at t.
The resulting uniform bound on vorticity and the total gradient dissipation
control the fourth power of the space-time L⁴ norm.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem CurlPath.causal_energy {x : X Ω} {F : ℝ → H Ω}
    {a : EnergyVelocity Ω ν T (val Ω x) F}
    (p : CurlPath a) (h : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖p.z t‖^2 + ν * (∫ r in Ioc (0:ℝ) t, ‖p.G r‖^2) ≤
      ‖curl Ω x‖^2 + ν⁻¹ * (∫ r in Ioc (0:ℝ) t, ‖F r‖^2) := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hμ := Measure.restrict_mono_set volume hs
  have hg : ∀ᵐ r ∂τ, DirichletGraph (curl Ω (a.w r)) (p.G r) := by
    filter_upwards [p.gradient,p.agrees] with r hr he
    rwa [← he]
  have he := h.enstrophy_estimate (z := p.z) hν (hf.mono_measure hμ)
    (p.dissipation.mono_measure hμ) (p.flux.mono_measure hμ)
    (ae_restrict_of_ae_restrict_of_subset hs hg) t (right_mem_Icc.mpr ht.1)
    (p.equation.chain p.continuous p.flux p.dissipation p.gradient ht)
  rw [intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc,
    ← p.value 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) x a.initial.symm] at he
  exact he

theorem Domain.uniform_four (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (x : X Ω) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → H Ω, MemLp F 2 τ →
      (∫ t in Icc 0 T, ‖F t‖^2) ≤ R →
      ∀ (a : EnergyVelocity Ω ν T (val Ω x) F) (p : CurlPath a),
        (∫ t in Icc 0 T, (scalarFour (p.z t))^4) ≤ C := by
  let B := ‖curl Ω x‖^2 + ν⁻¹ * R
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨ladyConstant^2 * B * (B/ν), by positivity, ?_⟩
  intro F hf hr a p
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖p.z t‖^2 + ν * (∫ r in Ioc (0:ℝ) t, ‖p.G r‖^2) ≤ B := by
    have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hi : (∫ r in Ioc 0 t, ‖F r‖^2) ≤ ∫ r in Icc 0 T, ‖F r‖^2 :=
      integral_mono_measure (Measure.restrict_mono_set _ hs)
        (Eventually.of_forall fun _ => sq_nonneg _) (hf.integrable_norm_pow (by norm_num))
    exact (p.causal_energy h hν hf t ht).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hi.trans hr) (inv_nonneg.mpr hν.le)) _)
  have hd : (∫ t in Icc 0 T, ‖p.G t‖^2) ≤ B/ν := by
    rw [integral_Icc_eq_integral_Ioc,le_div_iff₀ hν,mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he T (right_mem_Icc.mpr hT.le))
  have hi : Integrable (fun t => (scalarFour (p.z t))^4) τ := by
    simpa only [← pow_mul,show 2 * 2 = (4:ℕ) by rfl] using p.four_memLp.integrable_sq
  have hj : Integrable (fun t => ‖p.G t‖^2) τ := p.dissipation.integrable_norm_pow (by norm_num)
  refine (integral_mono_ae hi (hj.const_mul (ladyConstant^2 * B)) ?_).trans ?_
  · filter_upwards [p.gradient,ae_restrict_mem measurableSet_Icc] with t hg ht
    have hz : ‖p.z t‖^2 ≤ B := (le_add_of_nonneg_right
      (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)
    exact hg.lady.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (sq_nonneg _))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg _) hB)

end LocalizedBoundary
