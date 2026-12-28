module
public import SingleControl.ConeLag

/-! # One-step cost in terms of the preceding iterate -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

variable {u z : V Ω T} {η : ℝ}

theorem cost_continuous (d : ℝ) (w v : V Ω T) (hU : ContinuousOn U (Icc 0 T))
    (hW : ContinuousOn W (Icc 0 T)) (hT : 0 ≤ T) :
    ContinuousOn (cost d w v U W) (Icc 0 T) := by
  have hd : IntegrableOn (fun r => ‖w r - v r‖^2) (Icc 0 T) :=
    ((Lp.memLp w).sub (Lp.memLp v)).integrable_norm_pow (by norm_num)
  have hc : ContinuousOn (fun r => ∫ s in (0:ℝ)..r, ‖w s - v s‖^2) (Icc 0 T) := by
    rw [← uIcc_of_le hT] at hd ⊢
    exact intervalIntegral.continuousOn_primitive_interval hd
  exact ((hU.sub hW).norm.pow 2).add (continuousOn_const.mul hc)

theorem diff_nonneg (w v : V Ω T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ diff w v t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)

theorem cost_floor {d : ℝ} (hd : 0 < d) (w v : V Ω T) (U W : ℝ → H Ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U t - W t‖^2 ≤ cost d w v U W t :=
  le_add_of_nonneg_right (mul_nonneg hd.le (diff_nonneg w v ht))

theorem diff_full (w v : V Ω T) (hT : 0 ≤ T) : diff w v T = ‖w-v‖^2 := by
  rw [diff,intervalIntegral.integral_of_le hT,Lp.norm_sq_eq_integral_norm_sq,
    integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (Lp.coeFn_sub w v)] with r hr
  rw [hr,Pi.sub_apply]

theorem cost_full (d : ℝ) (w v : V Ω T) (U W : ℝ → H Ω) (hT : 0 ≤ T) :
    d * ‖w-v‖^2 ≤ cost d w v U W T := by
  rw [← diff_full w v hT]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem mass {f g r q : ℝ → ℝ} {a b c t : ℝ}
    (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hr : IntegrableOn r (Icc 0 T)) (hq : IntegrableOn q (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hp : ∀ s, 0 ≤ f s) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : ∀ s ∈ Icc 0 T, r s ≤ q s) :
    (∫ s in (0:ℝ)..t, a*f s + b*g s + c*r s) ≤
    a * (∫ s in (0:ℝ)..T, f s) + b * (∫ s in (0:ℝ)..t, g s) +
    c * (∫ s in (0:ℝ)..t, q s) := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hI {g : ℝ → ℝ} (h : IntegrableOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (h.mono_set sub)
  have hA : IntervalIntegrable (fun s => a*f s) volume 0 t := (hI hf).const_mul _
  have hB : IntervalIntegrable (fun s => b*g s) volume 0 t := (hI hg).const_mul _
  have hC : IntervalIntegrable (fun s => c*r s) volume 0 t := (hI hr).const_mul _
  have hAB : IntervalIntegrable (fun s => a*f s+b*g s) volume 0 t := hA.add hB
  rw [intervalIntegral.integral_add hAB hC,intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr hf
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall hp) hi)
    ha) _) (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1 (hI hr) (hI hq) (fun s hs => hl s (sub hs))) hc)

theorem Path.step (a : Path l ν x w (F+B u) U) (b : Path l ν y v (G+B z) W)
    (h : Domain Ω Γ) (hν : 0 < ν) (hB : Bounded B M) (hη : 0 < η)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    cost (δ h ν) w v U W t ≤ Real.exp (4*K^2/ν * ‖v‖^2) *
      (‖x-y‖^2 + (1/δ h ν * ‖F-G‖^2 + η * diff u z t +
        1/η*M^2 * ∫ r in (0:ℝ)..t, cost (δ h ν) w v U W r)) := by
  let D := rhs l ν w (F+B u) - rhs l ν v (G+B z)
  let A := fun r => 4*K^2/ν * ‖v r‖^2
  let d := fun r => ‖w r - v r‖^2
  let q := cost (δ h ν) w v U W
  let f := fun r => 1/δ h ν * ‖(F-G) r‖^2 + η*‖u r - z r‖^2 + 1/η*M^2 * ‖U r - W r‖^2
  have hδ := δ_pos h hν
  have hT := ht.1.trans ht.2
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hA : IntegrableOn A (Icc 0 T) :=
    ((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul _
  have hA' (r) : 0 ≤ A r := by unfold A; positivity
  have hw := (Lp.memLp w).sub (Lp.memLp v)
  have hd : IntegrableOn d (Icc 0 T) := hw.integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) :=
    cost_continuous _ _ _ a.continuous b.continuous hT
  have h₁ : IntegrableOn (fun r => 1/δ h ν * ‖(F-G) r‖^2) (Icc 0 T) :=
    ((Lp.memLp (F-G)).integrable_norm_pow (by norm_num)).const_mul _
  have h₂ : IntegrableOn (fun r => η*‖u r - z r‖^2) (Icc 0 T) :=
    (((Lp.memLp u).sub (Lp.memLp z)).integrable_norm_pow (by norm_num)).const_mul _
  have h₃ : IntegrableOn (fun r => 1/η*M^2 * ‖U r - W r‖^2) (Icc 0 T) :=
    (((a.continuous.sub b.continuous).norm.pow 2).integrableOn_Icc).const_mul _
  have hf : IntegrableOn f (Icc 0 T) := (h₁.add h₂).add h₃
  have hf' (r) : 0 ≤ f r := by unfold f; positivity
  have ha : (∫ r in (0:ℝ)..t, A r) ≤ 4*K^2/ν * ‖v‖^2 := by
    have hi : IntervalIntegrable A volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hA
    refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall hA') hi).trans_eq ?_
    unfold A
    rw [intervalIntegral.integral_const_mul,norm_time hT]
  have hmass : (∫ r in (0:ℝ)..t, f r) ≤
      1/δ h ν * ‖F-G‖^2 + η * diff u z t + 1/η*M^2 * ∫ r in (0:ℝ)..t, q r := by
    rw [← norm_time hT (F-G)]
    exact mass (f := fun r => ‖(F-G) r‖^2) (g := fun r => ‖u r - z r‖^2)
      (r := fun r => ‖U r - W r‖^2) (q := q)
      ((Lp.memLp (F-G)).integrable_norm_pow (by norm_num))
      (((Lp.memLp u).sub (Lp.memLp z)).integrable_norm_pow (by norm_num))
      (((a.continuous.sub b.continuous).norm.pow 2).integrableOn_Icc)
      hq.integrableOn_Icc ht (fun _ => sq_nonneg _) (by positivity) (by positivity)
      (fun _ hr => cost_floor hδ w v U W hr.1)
  have hmain : q t ≤ Real.exp (∫ r in (0:ℝ)..t, A r) *
      (‖x-y‖^2 + ∫ r in (0:ℝ)..t, f r) := by
    refine forced_comparison (ν := δ h ν) (T := t) (c := ‖x-y‖^2)
      (p := fun r => D r (w r - v r)) (hq.mono sub) (hA.mono_set sub) hA'
      (IntegrableOn.mono_set (power_integrable (EnergyVelocity.dual_sub a.dual b.dual) hw) sub)
      (hd.mono_set sub) (hf.mono_set sub) hf' (fun r hr =>
        congrArg (· + δ h ν * ∫ s in (0:ℝ)..r, d s) (a.power b h r (sub hr)))
      ?_ t ⟨ht.1,le_rfl⟩
    apply ae_restrict_of_ae_restrict_of_subset sub
    filter_upwards [a.subtract b,lag_power h l hν hB hη w v u z F G,
      ae_restrict_mem measurableSet_Icc] with r hr hp ht'
    change U r - W r = _ at hr
    have hcost := cost_floor hδ w v U W ht'.1
    rw [hr] at hcost
    unfold f
    rw [hr]
    exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (hA' r)))
  exact hmain.trans (mul_le_mul (Real.exp_le_exp.mpr ha) (add_le_add le_rfl hmass)
    (add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.1 (fun _ _ => hf' _)))
    (Real.exp_pos _).le)

end SingleControl.Cone.Rough
