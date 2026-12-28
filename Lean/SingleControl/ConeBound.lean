module
public import SingleControl.ConeEnergy

/-! # Energy and stability estimates with dual boundary data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem norm_time {E : Type*} [NormedAddCommGroup E] (hT : 0 ≤ T)
    (f : Lp E 2 (time T)) :
    (∫ t in (0:ℝ)..T, ‖f t‖^2) = ‖f‖^2 := by
  rw [intervalIntegral.integral_of_le hT,Lp.norm_sq_eq_integral_norm_sq,
    integral_Icc_eq_integral_Ioc]

def factor (h : Domain Ω Γ) (ν K M : ℝ) (v : V Ω T) (t : ℝ) :=
  Real.exp (∫ r in (0:ℝ)..t, 2/δ h ν * M^2 + 4*K^2/ν * ‖v r‖^2)

theorem Path.estimate (a : Path l ν x w (F+B w) U)
    (b : Path l ν y v (G+B v) W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(U-W) t‖^2 + δ h ν * (∫ r in (0:ℝ)..t, ‖w r - v r‖^2) ≤
    factor h ν K M v t * (‖x-y‖^2 + 2/δ h ν * ‖F-G‖^2) := by
  let D := rhs l ν w (F+B w) - rhs l ν v (G+B v)
  let A := fun r => 2/δ h ν * M^2 + 4*K^2/ν * ‖v r‖^2
  let d := fun r => ‖w r - v r‖^2
  let q := fun r => ‖(U-W) r‖^2 + δ h ν * (∫ s in (0:ℝ)..r, d s)
  let f := fun r => 2/δ h ν * ‖(F-G) r‖^2
  have hδ := δ_pos h hν
  have hT := ht.1.trans ht.2
  have hA : IntegrableOn A (Icc 0 T) :=
    (integrable_const _).add (((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul _)
  have hA' (r) : 0 ≤ A r := by unfold A; positivity
  have hf : IntegrableOn f (Icc 0 T) :=
    ((Lp.memLp (F-G)).integrable_norm_pow (by norm_num)).const_mul _
  have hf' (r) : 0 ≤ f r := by unfold f; positivity
  have hw := (Lp.memLp w).sub (Lp.memLp v)
  have hd : IntegrableOn d (Icc 0 T) := hw.integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun r => ∫ s in (0:ℝ)..r, d s) (Icc 0 T) := by
      rw [← uIcc_of_le hT] at hd ⊢
      exact intervalIntegral.continuousOn_primitive_interval hd
    exact ((a.continuous.sub b.continuous).norm.pow 2).add (continuousOn_const.mul hc)
  have he : (∫ r in (0:ℝ)..T, f r) = 2/δ h ν * ‖F-G‖^2 := by
    unfold f
    rw [intervalIntegral.integral_const_mul,norm_time hT]
  rw [← he]
  refine forced_comparison (ν := δ h ν) (c := ‖x-y‖^2) (p := fun r => D r (w r - v r))
    hq hA hA' (power_integrable (EnergyVelocity.dual_sub a.dual b.dual) hw)
    hd hf hf' (fun r hr => congrArg (· + δ h ν * ∫ s in (0:ℝ)..r, d s)
      (a.power b h r hr)) ?_ t ht
  filter_upwards [a.subtract b,difference_power h l hν hB w v F G,
    ae_restrict_mem measurableSet_Icc] with r hr hp ht'
  have hd₀ : 0 ≤ ∫ s in (0:ℝ)..r, d s :=
    intervalIntegral.integral_nonneg ht'.1 (fun _ _ => sq_nonneg _)
  unfold q
  rw [hr]
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hδ.le hd₀)) (hA' r)))

theorem factor_le (h : Domain Ω Γ) (K : ℝ) (hν : 0 < ν)
    (M : ℝ) (v : V Ω T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    factor h ν K M v t ≤ Real.exp (2/δ h ν * M^2*T + 4*K^2/ν * ‖v‖^2) := by
  have hδ := δ_pos h hν
  let a := 2/δ h ν * M^2
  let b := 4*K^2/ν
  have ha : IntervalIntegrable (fun _ => a) volume 0 T := intervalIntegrable_const
  have hi : IntervalIntegrable (fun r => b * ‖v r‖^2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr
      (((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul b)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun r => a+b*‖v r‖^2) :=
    Eventually.of_forall fun r => by change 0 ≤ a+b*‖v r‖^2; unfold a b; positivity
  apply Real.exp_le_exp.mpr
  refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hn (ha.add hi)).trans_eq ?_
  rw [intervalIntegral.integral_add ha hi,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,norm_time (ht.1.trans ht.2),sub_zero,smul_eq_mul,mul_comm T]

end SingleControl.Cone.Rough
