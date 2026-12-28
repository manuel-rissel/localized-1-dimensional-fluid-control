module
public import SingleControl.GridVelocity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A bistochastic kernel as a coupling -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {k : X → X → ℝ}

/-- The first coordinate is the arrival point. -/
def coupling (μ : Measure X) (k : X → X → ℝ) : Measure (X × X) :=
  (μ.prod μ).withDensity fun p => ENNReal.ofReal (k p.1 p.2)

structure Kernel (μ : Measure X) (k : X → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ k p.1 p.2
  bounded : ∃ M : ℝ, ∀ᵐ p ∂μ.prod μ, |k p.1 p.2| ≤ M
  row : ∀ᵐ x ∂μ, (∫ y, k x y ∂μ) = 1
  col : ∀ᵐ y ∂μ, (∫ x, k x y ∂μ) = 1

variable [IsFiniteMeasure μ]

theorem Kernel.target (h : Kernel μ k) : MeasurePreserving Prod.fst (coupling μ k) μ := by
  refine ⟨measurable_fst,?_⟩
  ext E hE
  rw [Measure.map_apply measurable_fst hE,coupling,withDensity_apply _
    (measurable_fst hE),show Prod.fst ⁻¹' E = E ×ˢ (univ : Set X) by ext; simp,
    setLIntegral_prod (fun p : X × X => ENNReal.ofReal (k p.1 p.2)) h.meas.ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  refine (lintegral_congr_ae ?_).trans (setLIntegral_one E)
  apply ae_restrict_of_ae
  filter_upwards [h.row,Measure.ae_ae_of_ae_prod h.nonneg] with x hx hp
  have hi : Integrable (k x) μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,hx,ENNReal.ofReal_one]

theorem Kernel.source (h : Kernel μ k) : MeasurePreserving Prod.snd (coupling μ k) μ := by
  refine ⟨measurable_snd,?_⟩
  ext E hE
  rw [Measure.map_apply measurable_snd hE,coupling,withDensity_apply _
    (measurable_snd hE),show Prod.snd ⁻¹' E = (univ : Set X) ×ˢ E by ext; simp,
    setLIntegral_prod_symm (fun p : X × X => ENNReal.ofReal (k p.1 p.2)) h.meas.ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  refine (lintegral_congr_ae ?_).trans (setLIntegral_one E)
  apply ae_restrict_of_ae
  filter_upwards [h.col,Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.nonneg)] with x hx hp
  have hi : Integrable (fun y => k y x) μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,hx,ENNReal.ofReal_one]

theorem Kernel.finite (h : Kernel μ k) : IsFiniteMeasure (coupling μ k) := by
  constructor
  have he : coupling μ k univ = μ univ := h.target.measure_preimage
    (MeasurableSet.univ.nullMeasurableSet (μ := μ))
  rw [he]
  exact measure_lt_top _ _

end SingleControl.Grid
