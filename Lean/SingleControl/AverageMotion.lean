module
public import SingleControl.IntegralKernel
public import SingleControl.ResetEvolutionAverage

/-! # Application to the uniform reset kernel -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {k : Plane → Plane → ℝ} {A : Set (Plane → Plane)}
local notation "μ" => volume.restrict Ω

theorem average_motion (dom : Domain Ω Γ) (hk : Kernel μ k)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Tiling μ A ε))
    {C : Set (Vorticity Ω)} (hC : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, ∃ hf : MeasurePreserving f μ μ, ∀ u ∈ C,
      ∀ w : Vorticity Ω, (⇑w =ᵐ[μ] fun x => ∫ y, k x y * u y ∂μ) →
      ‖val Ω (reconstruction dom.curl_bijective (rearrange hf u - w))‖ < ε := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have : IsFiniteMeasure (coupling μ k) := hk.finite
  obtain ⟨f,hf,hp,h⟩ := approximate_velocity dom hi hm hk.source hk.target ha hC he
  refine ⟨f,hf,hp,fun u hu w hw => ?_⟩
  rw [show w = transfer hk.source hk.target u from Lp.ext (hw.trans (hk.formula u).symm)]
  exact h u hu

theorem constant_kernel (dom : Domain Ω Γ) : Kernel μ (fun _ _ => (volume.real Ω)⁻¹) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hv : 0 < volume.real Ω := ENNReal.toReal_pos
    (dom.isOpen.measure_pos volume dom.nonempty).ne' dom.bounded.measure_lt_top.ne
  have he : (∫ _ : Plane, (volume.real Ω)⁻¹ ∂μ) = 1 := by
    rw [setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hv.ne']
  exact ⟨measurable_const,Eventually.of_forall (fun _ => (inv_pos.mpr hv).le),
    ⟨_,Eventually.of_forall (fun _ => le_rfl)⟩,Eventually.of_forall (fun _ => he),
    Eventually.of_forall (fun _ => he)⟩

theorem reset_motion (dom : Domain Ω Γ)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Tiling μ A ε))
    {C : Set (Vorticity Ω)} (hC : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, ∃ hf : MeasurePreserving f μ μ, ∀ u ∈ C,
      ‖val Ω (reconstruction dom.curl_bijective
        (rearrange hf u - Reset.average (Reset.unit dom) u))‖ < ε := by
  obtain ⟨f,hf,hp,h⟩ := average_motion dom (constant_kernel dom) hi hm ha hC he
  refine ⟨f,hf,hp,fun u hu => h u hu _ ?_⟩
  simp only [integral_const_mul]
  exact Reset.average_kernel dom u

end SingleControl.Grid
