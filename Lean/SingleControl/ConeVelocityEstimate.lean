module
public import SingleControl.ConeVelocityDistance

/-! # Stability for different transport velocities -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g g' : Lp (H1 Ω) 2 (time T)}
variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {ψ : Plane → ℝ} {z : X Ω}
variable {Z' : ℝ → H Ω} {L' : ℝ → Scalar Ω →L[ℝ] H Ω}
  {B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

private theorem two_norm_time {J : Type} [NormedAddCommGroup J]
    (hT : 0 ≤ T) (F : Lp J 2 (time T)) (d : Lp ℝ 2 (time T)) (a b : ℝ) :
    (∫ r in (0:ℝ)..T, a * ‖F r‖^2 + b * ‖d r‖^2) = a * ‖F‖^2 + b * ‖d‖^2 := by
  have hi : IntegrableOn (fun r => a * ‖F r‖^2) (Icc 0 T) :=
    ((Lp.memLp F).integrable_norm_pow (by norm_num)).const_mul _
  have hj : IntegrableOn (fun r => b * ‖d r‖^2) (Icc 0 T) :=
    ((Lp.memLp d).integrable_norm_pow (by norm_num)).const_mul _
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hj)]
  exact congrArg₂ (· + ·)
    ((intervalIntegral.integral_const_mul _ _).trans (congrArg (a * ·) (norm_time hT F)))
    ((intervalIntegral.integral_const_mul _ _).trans (congrArg (b * ·) (norm_time hT d)))

def driftFactor (h : Domain Ω Γ) (ν K M : ℝ) (v : V Ω T) (t : ℝ) :=
  Real.exp (∫ r in (0:ℝ)..t, 2/δ h ν * M^2 + (4*K^2/ν+1) * ‖v r‖^2)

theorem Path.driftEstimate (a : Path l ν x w (F+B w) U)
    (b : Path l ν y v (G+B' v) W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) (hD : DriftDistance B B' d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(U-W) t‖^2 + δ h ν * (∫ r in (0:ℝ)..t, ‖w r - v r‖^2) ≤
    driftFactor h ν K M v t * (‖x-y‖^2 + (2/δ h ν * ‖F-G‖^2 + ‖curl Ω‖^2 * ‖d‖^2)) := by
  let D := rhs l ν w (F+B w) - rhs l ν v (G+B' v)
  let A := fun r => 2/δ h ν * M^2 + (4*K^2/ν+1) * ‖v r‖^2
  let p := fun r => ‖w r - v r‖^2
  let q := fun r => ‖(U-W) r‖^2 + δ h ν * (∫ s in (0:ℝ)..r, p s)
  let f := fun r => 2/δ h ν * ‖(F-G) r‖^2 + ‖curl Ω‖^2 * ‖d r‖^2
  have hδ := δ_pos h hν
  have hT := ht.1.trans ht.2
  have hA : IntegrableOn A (Icc 0 T) :=
    (integrable_const _).add (((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul _)
  have hA' (r) : 0 ≤ A r := by unfold A; positivity
  have hf₁ : IntegrableOn (fun r => 2/δ h ν * ‖(F-G) r‖^2) (Icc 0 T) :=
    ((Lp.memLp (F-G)).integrable_norm_pow (by norm_num)).const_mul _
  have hf₂ : IntegrableOn (fun r => ‖curl Ω‖^2 * ‖d r‖^2) (Icc 0 T) :=
    ((Lp.memLp d).integrable_norm_pow (by norm_num)).const_mul _
  have hf : IntegrableOn f (Icc 0 T) := hf₁.add hf₂
  have hf' (r) : 0 ≤ f r := by unfold f; positivity
  have hw := (Lp.memLp w).sub (Lp.memLp v)
  have hd : IntegrableOn p (Icc 0 T) := hw.integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun r => ∫ s in (0:ℝ)..r, p s) (Icc 0 T) := by
      rw [← uIcc_of_le hT] at hd ⊢
      exact intervalIntegral.continuousOn_primitive_interval hd
    exact ((a.continuous.sub b.continuous).norm.pow 2).add (continuousOn_const.mul hc)
  have he : (∫ r in (0:ℝ)..T, f r) = 2/δ h ν * ‖F-G‖^2 + ‖curl Ω‖^2 * ‖d‖^2 :=
    two_norm_time hT (F-G) d _ _
  rw [← he]
  refine forced_comparison (ν := δ h ν) (c := ‖x-y‖^2) (p := fun r => D r (w r - v r))
    hq hA hA' (power_integrable (EnergyVelocity.dual_sub a.dual b.dual) hw)
    hd hf hf' (fun r hr => congrArg (· + δ h ν * ∫ s in (0:ℝ)..r, p s)
      (a.power b h r hr)) ?_ t ht
  filter_upwards [a.subtract b,drift_power h l hν hB hD w v F G,
    ae_restrict_mem measurableSet_Icc] with r hr hp ht'
  have hd₀ : 0 ≤ ∫ s in (0:ℝ)..r, p s :=
    intervalIntegral.integral_nonneg ht'.1 (fun _ _ => sq_nonneg _)
  unfold q
  rw [hr]
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hδ.le hd₀)) (hA' r)))

theorem driftFactor_le (h : Domain Ω Γ) (K : ℝ) (hν : 0 < ν)
    (M : ℝ) (v : V Ω T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    driftFactor h ν K M v t ≤ Real.exp (2/δ h ν * M^2*T + (4*K^2/ν+1) * ‖v‖^2) := by
  have hδ := δ_pos h hν
  let a := 2/δ h ν * M^2
  let b := (4*K^2/ν+1)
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



/-- Both the velocity at any time and the full strong-trajectory
integral are controlled by the initial, force and drift errors. -/
theorem Path.driftCompare (a : Path l ν x w (F+B w) U)
    (b : Path l ν y v (G+B' v) W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) (hD : DriftDistance B B' d)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t - W t‖^2 + δ h ν * ‖w-v‖^2 ≤
    2 * Real.exp (2/δ h ν * M^2*T + (4*K^2/ν+1) * ‖v‖^2) *
      (‖x-y‖^2 + (2/δ h ν * ‖F-G‖^2 + ‖curl Ω‖^2 * ‖d‖^2)) := by
  have hδ := δ_pos h hν
  have hT := ht.1.trans ht.2
  let c := ‖x-y‖^2 + (2/δ h ν * ‖F-G‖^2 + ‖curl Ω‖^2 * ‖d‖^2)
  have hc : 0 ≤ c := by unfold c; positivity
  let E := Real.exp (2/δ h ν * M^2*T + (4*K^2/ν+1) * ‖v‖^2) * c
  have he (r) (hr : r ∈ Icc 0 T) :
      ‖(U-W) r‖^2 + δ h ν * (∫ s in (0:ℝ)..r, ‖w s - v s‖^2) ≤ E :=
    (a.driftEstimate b h hν hB hD r hr).trans
      (mul_le_mul_of_nonneg_right (driftFactor_le h K hν M v r hr) hc)
  have hv : ‖U t - W t‖^2 ≤ E :=
    (cost_floor hδ w v U W ht.1).trans (he t ht)
  have h₀ : (∫ r in (0:ℝ)..T, ‖w r - v r‖^2) = ‖w-v‖^2 := by
    rw [← norm_time hT]
    apply interval_congr _ (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
    filter_upwards [Lp.coeFn_sub w v] with r hr
    rw [hr,Pi.sub_apply]
  have hw := (le_add_of_nonneg_left (sq_nonneg _)).trans (he T ⟨hT,le_rfl⟩)
  rw [h₀] at hw
  rw [mul_assoc (2:ℝ),two_mul]
  exact add_le_add hv hw
end SingleControl.Cone.Rough
