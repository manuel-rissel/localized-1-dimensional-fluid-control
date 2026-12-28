module
public import SingleControl.Passage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Strong convergence of the truncated transport on compact families -/
@[expose] public noncomputable section
namespace SingleControl.Cut.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology
variable {Ω Γ : Set Plane} {p : ℕ → Passage Ω} {q : Passage Ω}
local notation "μ" => volume.restrict Ω

theorem pointwise (h : ∀ᵐ x ∂μ, (∀ᶠ n in atTop, x ∈ (p n).active ↔ x ∈ q.active) ∧
    (x ∈ q.active → Tendsto (fun n => (p n).back x) atTop (𝓝 (q.back x))))
    {f : Plane → ℝ} (hf : Continuous f) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (p n).apply f x) atTop (𝓝 (q.apply f x)) := by
  filter_upwards [h] with x hx
  by_cases ht : x ∈ q.active
  · rw [apply,indicator_of_mem ht]
    refine ((hf.tendsto _).comp (hx.2 ht)).congr' ?_
    filter_upwards [hx.1] with n hn
    exact (indicator_of_mem (hn.mpr ht) (f ∘ (p n).back)).symm
  · rw [apply,indicator_of_notMem ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.1] with n hn
    exact (indicator_of_notMem (mt hn.mp ht) (f ∘ (p n).back)).symm

theorem on_test (dom : Domain Ω Γ)
    (h : ∀ᵐ x ∂μ, (∀ᶠ n in atTop, x ∈ (p n).active ↔ x ∈ q.active) ∧
      (x ∈ q.active → Tendsto (fun n => (p n).back x) atTop (𝓝 (q.back x))))
    {u : Vorticity Ω} {f : Plane → ℝ} (hf : Represents u f) :
    Tendsto (fun n => (p n).operator dom.isOpen u) atTop (𝓝 (q.operator dom.isOpen u)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨M,hM⟩ := hf.2.1.exists_bound_of_continuous hf.1.continuous
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hm (a : Passage Ω) : Measurable (a.apply f) :=
    (hf.1.continuous.measurable.comp a.area.measurable).indicator a.meas
  have hb (a : Passage Ω) (x : Plane) : ‖a.apply f x‖ ≤ M := by
    by_cases hx : x ∈ a.active
    · rw [apply,indicator_of_mem hx]
      exact hM _
    · rwa [apply,indicator_of_notMem hx,norm_zero]
  let G (n : ℕ) (x : Plane) := ‖(p n).apply f x - q.apply f x‖^2
  have hl : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ _ : Plane, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (M+M)^2)
      (fun n => (((hm _).sub (hm _)).norm.pow_const _).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall ?_) ?_
    · intro x
      rw [Real.norm_of_nonneg (show 0 ≤ G n x from sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hb _ _) (hb _ _))) _
    · filter_upwards [pointwise h hf.1.continuous] with x hx
      simpa [G] using ((hx.sub_const (q.apply f x)).norm.pow 2)
  rw [integral_zero] at hl
  have he (a : Passage Ω) : ⇑(a.operator dom.isOpen u) =ᵐ[μ] a.apply f :=
    (a.act_ae dom.isOpen u).trans (a.congr dom.isOpen hf.2.2.2.symm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (show Tendsto (fun n => Real.sqrt (∫ x, G n x ∂μ)) atTop (𝓝 0) by
    simpa using hl.sqrt).congr' (Eventually.of_forall fun n => ?_)
  have hsq : (∫ x, G n x ∂μ) =
      ‖(p n).operator dom.isOpen u - q.operator dom.isOpen u‖^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [he (p n),he q,Lp.coeFn_sub ((p n).operator dom.isOpen u)
      (q.operator dom.isOpen u)] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
  rw [hsq,Real.sqrt_sq (norm_nonneg _)]

theorem uniform (dom : Domain Ω Γ)
    (h : ∀ᵐ x ∂μ, (∀ᶠ n in atTop, x ∈ (p n).active ↔ x ∈ q.active) ∧
      (x ∈ q.active → Tendsto (fun n => (p n).back x) atTop (𝓝 (q.back x))))
    {C : Set (Vorticity Ω)} (hc : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ C, ‖(p n).operator dom.isOpen u - q.operator dom.isOpen u‖ < ε := by
  apply Grid.dense_inputs (K := ContinuousLinearMap.id ℝ (Vorticity Ω))
    dom.isOpen (q.op_norm _) (fun n => (p n).op_norm _) _ hc he
  intro x
  exact on_test dom h (representative_represents x)

end SingleControl.Cut.Passage
