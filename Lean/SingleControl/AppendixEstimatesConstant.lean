module
import Mathlib.Analysis.Normed.Module.Dual
public import SingleControl.AppendixEstimatesTest

/-! Vanishing distributional time derivative implies a.e. constancy,
also for a nonseparable Banach space. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℝ → E} {φ ψ : ℝ → ℝ}

omit [CompleteSpace E] in
theorem Test.pair (h : Test a b φ) (hf : LocallyIntegrableOn f (Ioo a b)) :
    Integrable (fun t => φ t • f t) volume :=
  HasWeakTimeDerivativeOn.integrable_smul_test hf h.smooth.continuous h.compact h.support

theorem zero_pair (h : HasWeakTimeDerivativeOn (Ioo a b) f 0)
    (hφ : Test a b φ) (h₀ : (∫ t, φ t) = 0) :
    (∫ t, φ t • f t) = 0 := by
  obtain ⟨ψ,hψ,hp⟩ := hφ.antiderivative h₀
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro ℓ
  rw [← ℓ.integral_comp_comm (hφ.pair h.locallyIntegrable_f)]
  have he := h.integral_eq ℓ ψ hψ.smooth hψ.compact hψ.support
  rw [hp] at he
  simp only [Pi.zero_apply,map_zero,zero_mul,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  simpa only [map_smul,smul_eq_mul,mul_comm] using he

theorem zero_derivative (hab : a < b) (h : HasWeakTimeDerivativeOn (Ioo a b) f 0) :
    ∃ c : E, ∀ᵐ t ∂volume.restrict (Ioo a b), f t = c := by
  obtain ⟨ψ,hψ,hp⟩ := unit_test hab
  let c : E := ∫ t, ψ t • f t
  refine ⟨c,(ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  have hf := h.locallyIntegrable_f
  have hc := (continuous_const (y := c)).locallyIntegrable (μ := (volume : Measure ℝ))
  have he : ∀ᵐ t ∂volume, t ∈ Ioo a b → f t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.sub (hc.locallyIntegrableOn _))
    intro φ hs hg ht
    have hφ : Test a b φ := ⟨hs,hg,ht⟩
    let q := ∫ t, φ t
    have hk := hψ.scale q
    have hz : (∫ t, (φ - q • ψ) t) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub hφ.integrable hk.integrable]
      simp [q,integral_const_mul,hp]
    have hi := zero_pair h (hφ.sub hk) hz
    simp only [Pi.sub_apply,sub_smul] at hi
    rw [integral_sub (hφ.pair hf) (hk.pair hf)] at hi
    simp only [Pi.smul_apply,smul_assoc,integral_smul] at hi
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (hφ.pair hf) (hφ.pair (hc.locallyIntegrableOn _)),integral_smul_const]
    exact hi
  exact he.mono fun t ht ht' => sub_eq_zero.mp (ht ht')

end SingleControl.AppendixEstimates
