module
public import SingleControl.ConservativeParts

/-! # Time testing of the physical pressure against arbitrary vector tests -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
local notation "μ" => volume.restrict Ω

variable {T ν : ℝ} {U A F : ℝ → H Ω} {p : TimeTest T →L[ℝ] Scalar Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)

theorem tested (dom : Domain Ω Γ) (hp : Physical dom T U A p)
    {φ : Plane → Vec} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) {V : H Ω} (hV : ⇑V =ᵐ[μ] φ)
    {d : Scalar Ω} (hd : ⇑d =ᵐ[μ] divergence φ) (L : ℝ → ℝ)
    (hl : ∀ᵐ t ∂τ, ∀ w : Scalar Ω, (⇑w =ᵐ[μ] fun x => ‖U t x‖^2) →
      L t = (1/2:ℝ) * ⟪d,w⟫_ℝ - ⟪V,turnField Ω (A t)⟫_ℝ) (χ : TimeTest T) :
    Integrable (fun t => deriv χ t * ⟪V,U t⟫_ℝ + χ t * L t) τ ∧
      ⟪d,p χ⟫_ℝ + (∫ t in Ioo 0 T, deriv χ t * ⟪V,U t⟫_ℝ + χ t * L t) = 0 := by
  obtain ⟨hU,hA,W,hW,hv,h⟩ := hp
  obtain ⟨v,c,he,hg⟩ := (h χ).2
  have h₁ := (testDeriv T χ).integrable_smul (local_time (u := U) (T := T)
    (fun a ha => hU.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc
      (Icc_subset_Icc_left ha.le)))
  simp only [deriv_apply] at h₁
  have h₂ := χ.integrable_smul hA
  have h₃ := χ.integrable_smul (hW.integrableOn.locallyIntegrableOn)
  let J := (innerSL ℝ V).comp (turnField Ω)
  let D := (1/2:ℝ) • innerSL ℝ d
  let I := innerSL ℝ V
  let f := fun t => I (deriv χ t • U t) - J (χ t • A t) + D (χ t • W t)
  have hF : f =ᵐ[τ] fun t => deriv χ t * ⟪V,U t⟫_ℝ + χ t * L t := by
    filter_upwards [hl,hv] with t ht hw
    rw [ht _ hw]
    simp only [f,I,J,D,ContinuousLinearMap.comp_apply,smul_apply,
      map_smul,innerSL_apply_apply,smul_eq_mul]
    ring
  have hi := I.integrable_comp h₁
  have hj := J.integrable_comp h₂
  have hk' := D.integrable_comp h₃
  refine ⟨((hi.sub hj).add hk').congr hF,?_⟩
  rw [offset_parts dom v hφ hk hs hV hd he,hg,integral_congr_ae hF.symm]
  unfold f
  have hij : Integrable (fun t => I (deriv χ t • U t) - J (χ t • A t)) τ := hi.sub hj
  rw [integral_add hij hk',integral_sub hi hj,I.integral_comp_comm h₁,
    J.integral_comp_comm h₂,D.integral_comp_comm h₃]
  simp only [I,J,D,inner_sub_right,ContinuousLinearMap.comp_apply,
    smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

end SingleControl.Pressure

