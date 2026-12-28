module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.CoastDefs
public import FlowAnalysis.SmoothEvolutionGluing
public import FlowAnalysis.PhysicalFreeBounds

/-!
# Rapid free arcs following a moving Euler trajectory

During the unforced smooth comparison arc, the comparison field is
`δ⁻¹ • Y (t/δ) + V (t/δ)`. Its forcing defect is exactly minus the free
Navier–Stokes drift of `V`, independently of the large background.
First-crossing estimates control the difference uniformly up to time
`δ*h`. The leading high-norm bound in `coast` depends only on `Y` and the
Sobolev order, before any perturbation or tolerance is chosen.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open PhysicalControlReachability PhysicalDifferenceEnergy PhysicalControlWords
open HigherEnergyEvolution HigherEnergyForcing DerivativeEnergyNorm
open PhysicalDriftLipschitz PhysicalPulseBounds FourierGalerkinDerivatives
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν h δ : ℝ} {Y V : ℝ → SmoothField}

def ansatz (Y V : ℝ → SmoothField) (δ t : ℝ) : SmoothField :=
  δ⁻¹ • Y (t / δ) + V (t / δ)

def defect (ν : ℝ) (v : SmoothField) : SmoothField := -rhsField ν v 0

theorem realize_defect (n : ℕ) (ν : ℝ) (v : SmoothField) :
    realize n (defect ν v) = -SmoothFreeEvolution.rhs n ν v := by
  rw [defect,map_neg,realize_rhsField,forced_rhs_eq,map_zero,map_zero,add_zero]

theorem correction (n : ℕ) (ν : ℝ) (u v : SmoothField) (hv : v ∈ solenoidalFields) :
    rhs n ν u (defect ν v) =
      SmoothFreeEvolution.rhs n ν u - SmoothFreeEvolution.rhs n ν v := by
  have hd : defect ν v ∈ solenoidalFields :=
    solenoidalFields.neg_mem (SmoothEvolutionGluing.rhsField_divergence _ _ _ hv)
  rw [forced_rhs_eq,projection_realize n _ hd,realize_defect,sub_eq_add_neg]

theorem time_mem (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc 0 (δ*h)) :
    t / δ ∈ Icc (0:ℝ) h :=
  ⟨div_nonneg ht.1 hδ.le,(div_le_iff₀ hδ).mpr (ht.2.trans_eq (mul_comm _ _))⟩

theorem ansatz_sol (hY : Euler h Y) (hV : Affine ν h Y V) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Icc 0 (δ*h)) : ansatz Y V δ t ∈ solenoidalFields :=
  solenoidalFields.add_mem (solenoidalFields.smul_mem _ (hY.sol _ (time_mem hδ ht)))
    (hV.sol _ (time_mem hδ ht))

private theorem drift_difference (n : ℕ) (ν c : ℝ) (u v : SmoothField) :
    SmoothFreeEvolution.rhs n ν (c • u + v) - SmoothFreeEvolution.rhs n ν v =
      c ^ 2 • (-selfConvection n u (smooth _) (periodic _)) +
        c • ((-ν) • viscousSobolev n u (smooth _) (periodic _) -
          projectedMixed n u v (smooth _) (smooth _) (periodic _) (periodic _)) := by
  have hv : viscousSobolev n (c • u + v : SmoothField) (smooth _) (periodic _) =
      c • viscousSobolev n u (smooth _) (periodic _) +
        viscousSobolev n v (smooth _) (periodic _) :=
    viscousSobolev_scaledField n u v (smooth _) (smooth _) (periodic _) (periodic _) c
  have hb : selfConvection n (c • u + v : SmoothField) (smooth _) (periodic _) =
      c^2 • selfConvection n u (smooth _) (periodic _) +
        c • projectedMixed n u v (smooth _) (smooth _) (periodic _) (periodic _) +
          selfConvection n v (smooth _) (periodic _) :=
    selfConvection_scaledField n u v (smooth _) (smooth _) (periodic _) (periodic _) c
  unfold SmoothFreeEvolution.rhs
  rw [hv,hb]
  module

/-- After Euler and affine cancellation, the remaining force is order one. -/
theorem ansatz_deriv (n : ℕ) (hY : Euler h Y) (hV : Affine ν h Y V) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Icc 0 (δ*h)) :
    HasDerivAt (fun r => realize n (ansatz Y V δ r))
      (rhs n ν (ansatz Y V δ t) (defect ν (V (t / δ)))) t := by
  have hs := time_mem hδ ht
  have he := hasDerivAt_rescaledCurve hδ.ne' (hY.deriv n _ hs) (hV.deriv n _ hs)
  rw [mul_div_cancel₀ _ hδ.ne'] at he
  rw [correction _ _ _ _ (hV.sol _ hs)]
  simp only [ansatz,map_add,map_smul,drift_difference]
  exact he

/-- The perturbation bound leaves two spare spatial derivatives for the defect. -/
theorem defect_bound (n : ℕ) (hν : 0 ≤ ν) (hδ : 0 < δ) {C t : ℝ}
    (hV : ∀ s ∈ Icc (0:ℝ) h, ‖realize (n+2) (V s)‖ ≤ C)
    (ht : t ∈ Icc 0 (δ*h)) :
    ‖realize n (defect ν (V (t / δ)))‖ ≤ residualConstant n ν C := by
  rw [realize_defect,norm_neg]
  exact rhs_norm_le _ hν _ (hV _ (time_mem hδ ht))

theorem ansatz_bound (n : ℕ) (hδ : 0 < δ) {B C t : ℝ}
    (hY : ∀ s ∈ Icc (0:ℝ) h, ‖realize n (Y s)‖ ≤ B)
    (hV : ∀ s ∈ Icc (0:ℝ) h, ‖realize n (V s)‖ ≤ C)
    (ht : t ∈ Icc 0 (δ*h)) :
    δ * ‖realize n (ansatz Y V δ t)‖ ≤ B + δ * C := by
  rw [ansatz,map_add,map_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ.le).trans ?_
  rw [mul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),
    ← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  exact add_le_add (hY _ (time_mem hδ ht))
    (mul_le_mul_of_nonneg_left (hV _ (time_mem hδ ht)) hδ.le)

/-- A first-crossing estimate with a bounded defect. It needs no smoothness
of the force as a function of time. The bound is uniform down to time zero. -/
theorem free_error (n : ℕ) (hn : 4 ≤ n) (hν : 0 ≤ ν)
    (D : SmoothFreeEvolution.Data ν) {T M R ε : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hε : 0 < ε)
    (v g : ℝ → SmoothField)
    (hv : ∀ t ∈ Icc (0:ℝ) T, v t ∈ solenoidalFields)
    (hd : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (fun s => realize n (v s))
      (rhs n ν (v t) (g t)) t)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ‖realize (n+3) (v t)‖ ≤ M)
    (hg : ∀ t ∈ Icc (0:ℝ) T, ‖realize n (g t)‖ ≤ R)
    (hsmall : Real.exp (2 * stabilityRate n M 1 * T) *
      (T * (2 * forcingCoefficient n 1 * R)) < min (ε^2) 1) :
    ‖realize n (D.curve (v 0) T - v T)‖ < ε := by
  let u := D.curve (v 0)
  have hv₀ := hv 0 (left_mem_Icc.mpr hT)
  have hc : ContinuousOn (fun t => realize n (v t)) (Icc (0:ℝ) T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let E := fun t => energyNorm n (realize n (u t - v t))^2
  let F := E ∘ clamp T
  have hE : ContinuousOn E (Icc (0:ℝ) T) := by
    simp only [E,map_sub]
    exact ((energyNorm_continuous n).comp_continuousOn
      ((SmoothFreeEvolution.continuousOn_interval D n _ hv₀ T).sub hc)).pow 2
  have hF : Continuous F := hE.comp_continuous (clamp_continuous T) (clamp_mem hT)
  have hF₀ : F 0 = 0 := by
    simp only [F,E,Function.comp_apply,clamp_eq (left_mem_Icc.mpr hT),u,D.initial,
      sub_self,map_zero,energyNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hA : 0 ≤ 2 * forcingCoefficient n 1 :=
    mul_nonneg (by norm_num) (forcingCoefficient_nonneg n zero_le_one)
  have hb' : F T < min (ε^2) 1 := by
    apply TimeEstimate.below ∅ (C := 2 * stabilityRate n M 1)
      (G := fun _ => 2 * forcingCoefficient n 1 * R) hT
      (mul_nonneg (by norm_num) (stabilityRate_nonneg n hM zero_le_one))
      (min_le_right _ _) hF hF₀ continuous_const.integrableOn_Icc
      (fun _ => mul_nonneg hA hR) (fun _ _ _ => continuousAt_const)
    · intro t ht _ hdiff
      have heq : E =ᶠ[𝓝 t] F := (clamp_eventually_eq ht).symm.fun_comp E
      rw [← heq.eq_of_nhds] at hdiff ⊢
      have hw := norm_realize_le_energyNorm n (u t - v t)
      have hnear : ‖realize n (u t - v t)‖ ≤ 1 := by
        unfold E at hdiff
        nlinarith
      have ht' := Ioo_subset_Icc_self ht
      have hdu : HasDerivAt (fun s => realize n (u s)) (rhs n ν (u t) 0) t := by
        rw [forced_rhs_eq,map_zero,map_zero,add_zero]
        exact D.hasDerivAt _ hv₀ n _ ht.1.le
      obtain ⟨r,hr,hr'⟩ := ReferenceStability.derivative_bound n hn hν u v
        (fun _ => 0) g hM (D.divergence _ hv₀ _) (hv t ht') hdu (hd t ht') (hb t ht') hnear
      rw [zero_sub,map_neg,norm_neg] at hr'
      exact ⟨r,hr.congr_of_eventuallyEq heq.symm,hr'.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg t ht') hA))⟩
    · rw [setIntegral_const,Real.volume_real_Icc_of_le hT,sub_zero,smul_eq_mul]
      exact hsmall
  have he : E T < ε^2 := by
    rw [show E T = F T by rw [show F = E ∘ clamp T from rfl, Function.comp_apply,
      clamp_eq (right_mem_Icc.mpr hT)]]
    exact hb'.trans_le (min_le_left _ _)
  apply (norm_realize_le_energyNorm n _).trans_lt
  unfold E u at he
  nlinarith

private theorem rapid_rate (n : ℕ) {B t : ℝ} (hB : 0 ≤ B)
    (hh : 0 < h) (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : t ≤ δ*h) :
    2 * stabilityRate n (B/δ) 1 * t ≤ 2 * stabilityRate n B 1 * h := by
  apply (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by norm_num)
      (stabilityRate_nonneg n (div_nonneg hB hδ.le) zero_le_one))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hh.le
  have he : backgroundCoefficient n (B/δ) * δ = backgroundCoefficient n B := by
    unfold backgroundCoefficient
    rw [mul_assoc,div_mul_cancel₀ _ hδ.ne']
  have hc := mul_le_of_le_one_right (cubicCoefficient_nonneg n) hδ'
  unfold stabilityRate
  linarith

/-- Uniform Sobolev accuracy of the complete smooth arc. The estimate still holds
if the initial affine perturbation varies with δ, provided its solution stays
in the indicated bounded set. -/
theorem smooth_arc (hν : 0 < ν) (hh : 0 < h) (n : ℕ) (hn : 4 ≤ n)
    (D : SmoothFreeEvolution.Data ν) (hY : Euler h Y)
    {B C ε : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε)
    (hb : ∀ t ∈ Icc (0:ℝ) h, ‖realize (n+3) (Y t)‖ ≤ B) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V : ℝ → SmoothField, Affine ν h Y V →
      (∀ t ∈ Icc (0:ℝ) h, ‖realize (n+3) (V t)‖ ≤ C) →
      ∀ t ∈ Icc 0 (δ*h),
        δ * ‖realize (n+3) (ansatz Y V δ t)‖ ≤ B+1 ∧
        ‖realize n (D.curve (δ⁻¹ • Y 0 + V 0) t - ansatz Y V δ t)‖ < ε := by
  let R := residualConstant n ν C
  have hR : 0 ≤ R := residualConstant_nonneg n hν.le hC
  let A := 2 * forcingCoefficient n 1 * R
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by norm_num) (forcingCoefficient_nonneg n zero_le_one)) hR
  let L := 2 * stabilityRate n (B+1) 1 * h
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, Real.exp L * (δ*h*A) < min (ε^2) 1 := by
    have hc : Continuous (fun δ : ℝ => Real.exp L * (δ*h*A)) := by fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually
      (Iio_mem_nhds (by simpa using lt_min (sq_pos_of_pos hε) zero_lt_one)))
  have hs' : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*C < 1 := by
    have hc : Continuous (fun δ : ℝ => δ*C) := by fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (Iio_mem_nhds (by simp)))
  have hs₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_mem_nhdsWithin,hs,hs',hs₁] with δ hδ hsmall hsmall' hδ'
  change 0 < δ at hδ
  intro V hV hV' t ht
  have hp (r : ℝ) (hr : r ∈ Icc 0 (δ*h)) :
      δ * ‖realize (n+3) (ansatz Y V δ r)‖ ≤ B+1 :=
    (ansatz_bound _ hδ hb hV' hr).trans (add_le_add le_rfl hsmall'.le)
  have hsub : Icc 0 t ⊆ Icc (0:ℝ) (δ*h) := Icc_subset_Icc_right ht.2
  have hi : δ⁻¹ • Y 0 + V 0 = ansatz Y V δ 0 := by rw [ansatz,zero_div]
  refine ⟨hp _ ht,?_⟩
  rw [hi]
  have hB' := add_nonneg hB zero_le_one
  apply free_error n hn hν.le D ht.1 (div_nonneg hB' hδ.le) hR hε
    (ansatz Y V δ) (fun r => defect ν (V (r / δ)))
    (fun r hr => ansatz_sol hY hV hδ (hsub hr))
    (fun r hr => ansatz_deriv n hY hV hδ (hsub hr))
  · intro r hr
    rw [le_div_iff₀ hδ,mul_comm]
    exact hp r (hsub hr)
  · intro r hr
    exact defect_bound n hν.le hδ
      (fun s hs => (PhysicalFreeBounds.realize_norm_mono (by omega) _).trans (hV' s hs))
      (hsub hr)
  · exact (mul_le_mul (Real.exp_le_exp.mpr (rapid_rate n hB' hh hδ hδ'.le ht.2))
      (mul_le_mul_of_nonneg_right ht.2 hA) (mul_nonneg ht.1 hA) (Real.exp_pos L).le).trans_lt hsmall

/-- The high-order bound precedes the choice of the affine perturbation.
This ordering permits finite covers of incoming states at arbitrarily small
tolerance in the original phase norm. -/
theorem coast (hν : 0 < ν) (hh : 0 < h) (m : ℕ) (hm : 1 ≤ m)
    (D : SmoothFreeEvolution.Data ν) (hY : Euler h Y) :
    ∃ B ≥ (0:ℝ), ∀ V : ℝ → SmoothField, Affine ν h Y V → ∀ ε > 0,
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (∀ t ∈ Icc 0 (δ*h), δ * ‖realize (m+3) (D.curve (δ⁻¹ • Y 0 + V 0) t)‖ ≤ B) ∧
        dist (realize m (D.curve (δ⁻¹ • Y 0 + V 0) (δ*h)))
          (δ⁻¹ • realize m (Y h) + realize m (V h)) < ε := by
  have hy : ContinuousOn (fun t => realize (m+3+3) (Y t)) (Icc (0:ℝ) h) :=
    fun t ht => (hY.deriv _ _ ht).continuousAt.continuousWithinAt
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hh.le))
  refine ⟨B+1+1, by positivity, ?_⟩
  intro V hV ε hε
  have hv : ContinuousOn (fun t => realize (m+3+3) (V t)) (Icc (0:ℝ) h) :=
    fun t ht => (hV.deriv _ _ ht).continuousAt.continuousWithinAt
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0 (left_mem_Icc.mpr hh.le))
  have hs := smooth_arc hν hh (m+3) (by omega) D hY hB hC (lt_min hε zero_lt_one) hb
  have hs₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_mem_nhdsWithin,hs,hs₁] with δ hδ h hδ'
  change 0 < δ at hδ
  constructor
  · intro t ht
    obtain ⟨hbig,hsmall⟩ := h V hV hc t ht
    let w := D.curve (δ⁻¹ • Y 0 + V 0) t
    let z := ansatz Y V δ t
    have hw : ‖realize (m+3) w‖ ≤
        ‖realize (m+3) z‖ + ‖realize (m+3) (w-z)‖ := by
      apply le_trans _ (norm_add_le _ _)
      rw [← map_add,add_sub_cancel]
    apply (mul_le_mul_of_nonneg_left hw hδ.le).trans
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left
      (PhysicalFreeBounds.realize_norm_mono (by omega) z) hδ.le).trans hbig)
      ((mul_le_of_le_one_right hδ.le (hsmall.le.trans (min_le_right _ _))).trans hδ'.le)
  · have he := (h V hV hc _ (right_mem_Icc.mpr (mul_nonneg hδ.le hh.le))).2
    have he' := (PhysicalFreeBounds.realize_norm_mono (Nat.le_add_right m 3) _).trans_lt
      (he.trans_le (min_le_left _ _))
    rw [ansatz,mul_div_cancel_left₀ _ hδ.ne',map_sub,map_add,map_smul,← dist_eq_norm] at he'
    exact he'

end ControlFoundations.ScalarForcing.Coast
