module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinODE

/-!
# A forced scalar heat mode

The one-dimensional Galerkin system with diffusion κ and no convection
allows a square-integrable load. Its energy identity gives the estimate
on every initial subinterval by completing the square.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set FlowAnalysis.FiniteGalerkinODE

theorem heat_mode {T κ : ℝ} (hT : 0 < T) (hk : 0 < κ) (x : ℝ) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, c t = x + ∫ s in (0:ℝ)..t, f s - κ * c s) ∧
      ∀ t ∈ Icc 0 T, (c t)^2 + κ * (∫ s in Icc (0:ℝ) t, (c s)^2) ≤
        x^2 + κ⁻¹ * ∫ s in Icc (0:ℝ) t, (f s)^2 := by
  let P : VariationalGalerkinProblem ℝ :=
    { system :=
        { diffusion := κ • ContinuousLinearMap.mul ℝ ℝ
          convection := 0
          convectionBound := 0
          convectionBound_nonneg := le_rfl
          convection_norm_le := by intros; simp
          diffusion_nonneg := fun r => mul_nonneg hk.le (mul_self_nonneg r)
          convection_skew := by intros; simp }
      initial := x
      forcing := fun s => ContinuousLinearMap.mul ℝ ℝ (f s) }
  have hr (s r : ℝ) : P.rhs s r = f s - κ * r := by
    have he := P.inner_rhs s r 1
    rw [Real.inner_apply,mul_one] at he
    change P.rhs s r = -(κ * (r * 1)) - 0 + f s * 1 at he
    linarith
  obtain ⟨u⟩ := P.exists_energySolution hT.le (hf.continuousLinearMap_comp _)
  refine ⟨u.u,u.continuous,?_,?_⟩
  · intro t ht
    simpa only [hr] using u.equation t ht
  intro t ht
  have he := u.balance t ht
  change ‖u.u t‖^2 + 2 * (∫ s in (0:ℝ)..t, κ * (u.u s * u.u s)) =
    ‖x‖^2 + 2 * (∫ s in (0:ℝ)..t, f s * u.u s) at he
  simp only [Real.norm_eq_abs,sq_abs,← sq,intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc,integral_const_mul] at he
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hft := hf.mono_measure (Measure.restrict_mono_set _ hsub)
  have hc : MemLp u.u 2 (volume.restrict (Icc 0 t)) :=
    (memLp_two_iff_integrable_sq_norm
      ((u.continuous.mono hsub).aestronglyMeasurable measurableSet_Icc)).mpr
      ((u.continuous.mono hsub).norm.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun s => f s * u.u s) (Icc 0 t) := hft.integrable_mul hc
  have hm : (∫ s in Icc (0:ℝ) t, 2 * (f s * u.u s)) ≤
      ∫ s in Icc (0:ℝ) t, κ * (u.u s)^2 + κ⁻¹ * (f s)^2 := by
    apply setIntegral_mono_on (hw.const_mul 2)
      ((hc.integrable_sq.const_mul κ).add (hft.integrable_sq.const_mul κ⁻¹)) measurableSet_Icc
    intro s _
    simp only [Pi.add_apply]
    apply le_of_mul_le_mul_left _ hk
    rw [mul_add,← mul_assoc κ κ⁻¹,mul_inv_cancel₀ hk.ne']
    linarith only [sq_nonneg (κ * u.u s - f s)]
  rw [integral_const_mul,integral_add (hc.integrable_sq.const_mul κ)
    (hft.integrable_sq.const_mul κ⁻¹),integral_const_mul,integral_const_mul] at hm
  linarith only [he,hm]

end LocalizedBoundary
