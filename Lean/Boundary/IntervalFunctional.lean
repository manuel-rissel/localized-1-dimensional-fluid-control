module
public import Boundary.ModeEquation

/-! # Time integrals as continuous linear functionals -/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory

/-- Pairing with the indicator of `(0,t]` realizes evaluation of the time
primitive as a continuous linear functional on the fixed time space. -/
theorem interval_functional {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ L : Lp ℝ 2 (volume.restrict (Icc 0 T)) →L[ℝ] ℝ,
      ∀ f, L f = ∫ s in (0:ℝ)..t, f s := by
  have hs : Ioc 0 t ⊆ Icc 0 T := fun _ hx ↦ ⟨hx.1.le, hx.2.trans ht.2⟩
  have hm : volume.restrict (Icc 0 T) (Ioc 0 t) ≠ ⊤ := measure_ne_top _ _
  refine ⟨innerSL ℝ (indicatorConstLp 2 measurableSet_Ioc hm (1 : ℝ)), fun f ↦ ?_⟩
  rw [innerSL_apply_apply, L2.inner_indicatorConstLp_one,
    Measure.restrict_restrict_of_subset hs, intervalIntegral.integral_of_le ht.1]

end LocalizedBoundary
