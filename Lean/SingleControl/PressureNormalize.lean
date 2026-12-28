module
public import SingleControl.PressureTotal

/-! # Normalization of the physical pressure -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

local notation "μ" => volume.restrict Ω

theorem normalize (dom : Domain Ω Γ) :
    ∃ B : Scalar Ω →L[ℝ] Scalar Ω, ∀ u,
      (∫ x in Ω, B u x) = 0 ∧ ∃ c : ℝ, ⇑(B u) =ᵐ[μ] fun x => u x - c := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let z : Scalar Ω := Lp.const 2 μ (1:ℝ)
  have hz : ⇑z =ᵐ[μ] fun _ => (1:ℝ) := Lp.coeFn_const 2 μ (1:ℝ)
  let I : Scalar Ω →L[ℝ] ℝ := innerSL ℝ z
  have he (u : Scalar Ω) : I u = ∫ x in Ω, u x := by
    change ⟪z,u⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx,Real.inner_apply,one_mul]
  have hp : 0 < I z := by
    rw [he,integral_congr_ae hz,setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (dom.isOpen.measure_pos volume dom.nonempty).ne'
      dom.bounded.measure_lt_top.ne
  let A := (I z)⁻¹ • I
  let B := ContinuousLinearMap.id ℝ (Scalar Ω) -
    (ContinuousLinearMap.toSpanSingleton ℝ z).comp A
  refine ⟨B,fun u => ?_⟩
  change (∫ x in Ω, (u - A u • z : Scalar Ω) x) = 0 ∧ _
  constructor
  · rw [← he,map_sub,map_smul,smul_eq_mul]
    change I u - ((I z)⁻¹ * I u) * I z = 0
    rw [mul_comm (I z)⁻¹, mul_assoc,inv_mul_cancel₀ hp.ne',mul_one,sub_self]
  · refine ⟨A u,?_⟩
    change ⇑(u - A u • z : Scalar Ω) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub u (A u • z),Lp.coeFn_smul (A u) z,hz] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,mul_one]

end SingleControl.Pressure

