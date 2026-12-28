module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Viscous

/-!
# Difference of two rescaled smooth perturbations

In the difference equation the two order-one viscosity sources cancel.
The remaining forcing is bounded in Hⁿ by the sum of the two small
parameters times a uniform Hⁿ⁺² drift bound.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open HigherEnergyEvolution HigherEnergyForcing DerivativeEnergyNorm
open PhysicalDriftLipschitz PhysicalPulseBounds HydrodynamicError
open PeriodicSobolev BoundedDerivative SobolevLens SmoothSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν h δ η : ℝ} {Y V W : ℝ → SmoothField}

private theorem energy_estimate (_hh : 0 < h) (hY : Background h Y)
    (n : ℕ) (hn : 4 ≤ n) {B F : ℝ} (hB : 0 ≤ B)
    (hy : ∀ t ∈ Icc (0:ℝ) h, ‖realize (n+3) (Y t)‖ ≤ B)
    (hv : ∀ t ∈ Icc (0:ℝ) h, V t ∈ solenoidalFields) (hinit : V 0 = 0)
    (f : ℝ → Sobolev (n:ℝ))
    (hf : ∀ t ∈ Icc (0:ℝ) h, ‖f t‖ ≤ F)
    (hd : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => realize n (V s))
      (f t - projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _)) t) :
    ∀ t ∈ Icc (0:ℝ) h, ‖realize n (V t)‖^2 ≤
      Real.exp (linearCoefficient n B * h) * ((forcingCoefficient n F)^2 * h) := by
  let E := fun t => energyNorm n (realize n (V t))^2
  have hE : ContinuousOn E (Icc (0:ℝ) h) :=
    ((energyNorm_continuous n).comp_continuousOn
      (show ContinuousOn (fun t => realize n (V t)) (Icc (0:ℝ) h) from
        fun t ht => (hd t ht).continuousAt.continuousWithinAt)).pow 2
  have hE₀ : E 0 = 0 := by simp only [E,hinit,map_zero,energyNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  have henergy (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) :
      HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ linearCoefficient n B * E t + (forcingCoefficient n F)^2 := by
    let d := f t - projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _)
    have he := energyEnvelope_hasDerivAt n (fun s => ((V s : SmoothField) : (ℝ × ℝ) → ℝ × ℝ))
      (fun s => smooth _) (fun s => periodic _)
      (fun a => multiDerivative n a d) t
      (fun a => hasDerivAt_derivativeField_of_planarSobolev n a
        (fun s => ((V s : SmoothField) : (ℝ × ℝ) → ℝ × ℝ)) (fun s => smooth _)
        (fun s => periodic _) (hd t ht))
    have he' : HasDerivAt E (2 * energyScale n * ∑ a : MultiIndex n,
        (inner ℂ (multiDerivative n a d)
          (derivativeField n (ofPeriodicPlanar (V t) (smooth _) (periodic _)) a)).re) t := by
      simpa only [E,energyNorm_realize_sq] using he
    have hp := forced_high_riccati_bound n hn (Y t) (V t) (smooth _) (smooth _)
      (periodic _) (periodic _) (hY.sol _ ht) (hv _ ht) d (f t)
      (δ := 0) (ν := 0) (left_mem_Icc.mpr zero_le_one) le_rfl hB (hy t ht) (hf t ht)
      (by simp only [d,zero_smul,add_zero,sub_add_cancel])
    rw [he'.deriv]
    refine ⟨he',?_⟩
    simpa only [E,zero_mul,add_zero,energyNorm_realize_sq] using hp
  intro t ht
  have hm : Icc 0 t ⊆ Icc (0:ℝ) h := Icc_subset_Icc_right ht.2
  have ha := linearCoefficient_nonneg n hB
  have hg := FiniteSwitchInhomogeneousGronwall.endpoint_le ∅ ht.1 ha
    (sq_nonneg (forcingCoefficient n F)) (hE.mono hm)
    (f' := deriv E) (fun r hr _ => (henergy r (hm (Ioo_subset_Icc_self hr))).1)
    (fun r hr _ => (henergy r (hm (Ioo_subset_Icc_self hr))).2)
  rw [sub_zero,hE₀,zero_add] at hg
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_realize_le_energyNorm n _) 2).trans hg).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha))
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) ht.1)
    (Real.exp_pos _).le

theorem linear_error (hν : 0 ≤ ν) (hh : 0 < h) (hY : Background h Y)
    (n : ℕ) (hn : 4 ≤ n) {B C : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hy : ∀ t ∈ Icc (0:ℝ) h, ‖realize (n+3) (Y t)‖ ≤ B)
    (hv : ∀ t ∈ Icc (0:ℝ) h, ‖realize (n+2) (V t)‖ ≤ C)
    (hw : ∀ t ∈ Icc (0:ℝ) h, ‖realize (n+2) (W t)‖ ≤ C)
    (hV : Viscous ν h δ Y V) (hW : Viscous ν h η Y W) (hinit : V 0 = W 0) :
    ∀ t ∈ Icc (0:ℝ) h, ‖realize n (V t - W t)‖^2 ≤
      Real.exp (linearCoefficient n B * h) *
        ((forcingCoefficient n ((δ+η)*residualConstant n ν C))^2 * h) := by
  let f := fun t => δ • SmoothFreeEvolution.rhs n ν (V t) -
    η • SmoothFreeEvolution.rhs n ν (W t)
  apply energy_estimate (V := fun t => V t - W t) hh hY n hn hB hy
    (fun t ht => solenoidalFields.sub_mem (hV.sol t ht) (hW.sol t ht))
    (sub_eq_zero.mpr hinit) f
  · intro t ht
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hδ,abs_of_nonneg hη,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (rhs_norm_le n hν _ (hv t ht)) hδ)
      (mul_le_mul_of_nonneg_left (rhs_norm_le n hν _ (hw t ht)) hη)
  · intro t ht
    have hm : projectedMixed n (Y t) (V t - W t : SmoothField)
        (smooth _) (smooth _) (periodic _) (periodic _) =
        projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) -
        projectedMixed n (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _) :=
      projectedMixed_sub_right n _ _ _ (smooth _) (smooth _) (smooth _)
        (periodic _) (periodic _) (periodic _)
    simp only [map_sub,hm,f]
    convert (hV.deriv n _ ht).fun_sub (hW.deriv n _ ht) using 1
    abel

end ControlFoundations.ScalarForcing.Coast
