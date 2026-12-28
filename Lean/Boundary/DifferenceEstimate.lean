module
public import Boundary.TransportStability
public import Boundary.VelocityRHS
public import Boundary.PowerLimit

/-!
# Continuous dependence for the fixed forcing

Testing the difference with itself cancels the prescribed force. The
skew estimate retains half the dissipation. Its remaining coefficient
is the squared energy-space norm of the reference solution, integrable
in time. This permits the comparison at every time of the closed interval.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The forcing cancels before estimating the convection term. -/
theorem Domain.difference_power (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (F : ℝ → H Ω) (u v : ℝ → X Ω) (t : ℝ) :
    2 * (velocityRHS l ν F u - velocityRHS l ν F v) t (u t - v t) +
        ν * ‖curl Ω (u t - v t)‖^2 ≤
      (4 * K^2 / ν) * ‖v t‖^2 * ‖val Ω (u t - v t)‖^2 := by
  have hd : ⟪curl Ω (u t - v t),curl Ω (u t)⟫_ℝ -
      ⟪curl Ω (u t - v t),curl Ω (v t)⟫_ℝ = ‖curl Ω (u t - v t)‖^2 := by
    rw [← inner_sub_right,← (curl Ω).map_sub,real_inner_self_eq_norm_sq]
  rw [Pi.sub_apply,sub_apply,velocityRHS_apply,velocityRHS_apply]
  linear_combination h.transport_stability l hν (u t) (v t) - 2 * ν * hd

set_option maxHeartbeats 700000 in
/-- The estimate is stated for a continuous representative of the
velocity difference and an integrated energy identity. -/
theorem Domain.difference_dissipation (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (F : ℝ → H Ω) (u v : ℝ → X Ω) (z : ℝ → H Ω)
    (hc : ContinuousOn z (Icc 0 T)) (hv : MemLp v 2 τ)
    (ha : z =ᵐ[τ] fun t => val Ω (u t - v t))
    (hd : MemLp (velocityRHS l ν F u - velocityRHS l ν F v) 2 τ)
    (hw : MemLp (u - v) 2 τ) {c : ℝ}
    (he : ∀ t ∈ Icc 0 T, ‖z t‖^2 = c + 2 * ∫ r in (0:ℝ)..t,
      (velocityRHS l ν F u - velocityRHS l ν F v) r (u r - v r))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖curl Ω (u r - v r)‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..t, (4*K^2/ν)*‖v r‖^2) * c := by
  let a (r : ℝ) := (4 * K^2 / ν) * ‖v r‖^2
  let d (r : ℝ) := ‖curl Ω (u r - v r)‖^2
  let q (r : ℝ) := ‖z r‖^2 + ν * (∫ x in (0:ℝ)..r, d x)
  let p (r : ℝ) := (velocityRHS l ν F u - velocityRHS l ν F v) r (u r - v r)
  have hi : IntegrableOn a (Icc 0 T) := (hv.integrable_norm_pow (by norm_num)).const_mul _
  have hp : IntegrableOn p (Icc 0 T) := power_integrable hd hw
  have hi' : IntegrableOn d (Icc 0 T) :=
    ((curl Ω).comp_memLp' hw).integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hd' : ContinuousOn (fun r => ∫ x in (0:ℝ)..r, d x) (Icc 0 T) := by
      rw [← uIcc_of_le (ht.1.trans ht.2)] at hi' ⊢
      exact intervalIntegral.continuousOn_primitive_interval hi'
    exact (hc.norm.pow 2).add (continuousOn_const.mul hd')
  have h₀ (r : ℝ) : 0 ≤ a r := by unfold a; positivity
  have hle : (fun r => 2 * p r + ν * d r) ≤ᵐ[τ] (fun r => a r * q r) := by
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with r hr hrt
    have hh : 0 ≤ ∫ x in (0:ℝ)..r, d x :=
      intervalIntegral.integral_nonneg hrt.1 (fun _ _ => sq_nonneg _)
    dsimp only [q]
    rw [hr]
    exact (h.difference_power l hν F u v r).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hν.le hh)) (h₀ r))
  refine gronwall_majorant hq hi (Eventually.of_forall h₀) (fun s hs => ?_) t ht
  have sub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hpi : IntervalIntegrable (fun r => 2 * p r) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr ((hp.mono_set sub).const_mul 2)
  have hdi : IntervalIntegrable (fun r => ν * d r) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr ((hi'.mono_set sub).const_mul ν)
  have H := intervalIntegral.integral_mono_ae_restrict hs.1 (hpi.add hdi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((hi.mul_continuousOn hq isCompact_Icc).mono_set sub))
    (hle.filter_mono (ae_mono (Measure.restrict_mono_set _ sub)))
  rw [intervalIntegral.integral_add hpi hdi,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at H
  unfold q
  rw [he s hs,add_assoc]
  exact add_le_add le_rfl H

set_option maxHeartbeats 700000 in
/-- The velocity difference alone satisfies the same exponential estimate. -/
theorem Domain.difference_estimate (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (F : ℝ → H Ω) (u v : ℝ → X Ω) (z : ℝ → H Ω)
    (hc : ContinuousOn z (Icc 0 T)) (hv : MemLp v 2 τ)
    (ha : z =ᵐ[τ] fun t => val Ω (u t - v t))
    (hd : MemLp (velocityRHS l ν F u - velocityRHS l ν F v) 2 τ)
    (hw : MemLp (u - v) 2 τ) {c : ℝ}
    (he : ∀ t ∈ Icc 0 T, ‖z t‖^2 = c + 2 * ∫ r in (0:ℝ)..t,
      (velocityRHS l ν F u - velocityRHS l ν F v) r (u r - v r))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 ≤ Real.exp (∫ r in (0:ℝ)..t, (4*K^2/ν)*‖v r‖^2) * c := by
  have hn : 0 ≤ ∫ r in (0:ℝ)..t, ‖curl Ω (u r - v r)‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hn)).trans
    (h.difference_dissipation l hν F u v z hc hv ha hd hw he t ht)

end LocalizedBoundary
