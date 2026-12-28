module
public import SingleControl.GridKernel
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Pointwise formula for the transfer of a bounded kernel -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter LocalizedBoundary
open scoped InnerProductSpace

variable {Ω : Set (ℝ × ℝ)} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {r s : Y → ℝ × ℝ} {k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
local notation "μ" => volume.restrict Ω

theorem transfer_set [IsFiniteMeasure (volume.restrict Ω)]
    (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ)
    (u : Vorticity Ω) {E : Set (ℝ × ℝ)} (he : MeasurableSet E) :
    ∫ x in E, transfer hr hs u x ∂μ = ∫ y in s ⁻¹' E, u (r y) ∂ν := by
  let h (x : ℝ × ℝ) := E.indicator (fun _ => (1:ℝ)) x
  have hh : MemLp h 2 μ := (memLp_const _).indicator he
  let v := hh.toLp h
  let w := transfer hr hs u
  have h₁ : ∫ x in E, w x ∂μ = ⟪v,w⟫_ℝ := by
    rw [← integral_indicator he,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    change v x = h x at hx
    by_cases ht : x ∈ E <;> simp [hx,h,ht]
  rw [h₁]
  unfold w
  rw [transfer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def,← integral_indicator (hs.measurable he)]
  have eu : (pull hr u : Y → ℝ) =ᵐ[ν] ⇑u ∘ r := Lp.coeFn_compMeasurePreserving u hr
  have ev : (pull hs v : Y → ℝ) =ᵐ[ν] h ∘ s :=
    (Lp.coeFn_compMeasurePreserving v hs).trans
      (hs.quasiMeasurePreserving.ae_eq_comp hh.coeFn_toLp)
  apply integral_congr_ae
  filter_upwards [eu,ev] with y hu hv
  by_cases ht : s y ∈ E <;> simp [hu,hv,h,ht]

theorem Kernel.formula [IsFiniteMeasure (volume.restrict Ω)]
    (hk : Kernel μ k) (u : Vorticity Ω) :
    ⇑(transfer hk.source hk.target u) =ᵐ[μ] fun x => ∫ y, k x y * u y ∂μ := by
  have hu := (Lp.memLp u).integrable (by norm_num)
  obtain ⟨M,hM⟩ := hk.bounded
  let F (p : (ℝ × ℝ) × (ℝ × ℝ)) := k p.1 p.2 * u p.2
  have hF : Integrable F ((μ).prod μ) :=
    (hu.comp_snd μ).bdd_mul hk.meas.aestronglyMeasurable
      (show ∀ᵐ p ∂(μ).prod μ, ‖Function.uncurry k p‖ ≤ M by simpa [Real.norm_eq_abs,Function.uncurry] using hM)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((Lp.memLp _).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => hF.integral_prod_left.integrableOn) ?_
  intro E hE _
  rw [transfer_set _ _ _ hE,show Prod.fst ⁻¹' E = E ×ˢ (univ : Set (ℝ × ℝ)) by ext; simp]
  have hs : MeasurableSet (E ×ˢ (univ : Set (ℝ × ℝ))) := hE.prod MeasurableSet.univ
  refine Eq.trans ?_ (show (∫ p in E ×ˢ univ, F p ∂(μ).prod μ) = _ from by
    rw [setIntegral_prod F hF.integrableOn,Measure.restrict_univ])
  rw [← integral_indicator hs,← integral_indicator hs,coupling]
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (k p.1 p.2)) :=
    hk.meas.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hk.nonneg] with p hp
  by_cases ht : p.1 ∈ E <;> simp [ht,ENNReal.toReal_ofReal hp,F]

end SingleControl.Grid
