module
public import Boundary.ContinuousVelocity
public import Boundary.DualDifference
public import Boundary.DifferenceEstimate
public import Boundary.EnergyFlow

/-!
# Dependence on the initial velocity and external force

For different forces the energy identity contains the work of their
difference against the velocity difference. Young's inequality adds one
to the Grönwall coefficient and the squared L² distance of the forces
to the initial energy bound.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Retain the dissipation from the same-force estimate and bound the
additional work by the two squared norms. -/
theorem Domain.forced_difference_power (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (F G : ℝ → H Ω) (u v : ℝ → X Ω) (t : ℝ) :
    2 * (velocityRHS l ν F u - velocityRHS l ν G v) t (u t - v t) +
        ν * ‖curl Ω (u t - v t)‖^2 ≤
      ‖F t - G t‖^2 + (1 + (4*K^2/ν)*‖v t‖^2) * ‖val Ω (u t - v t)‖^2 := by
  have hp := h.difference_power l hν F u v t
  have hn := sq_nonneg ‖val Ω (u t - v t) - (F t - G t)‖
  rw [norm_sub_sq_real, inner_sub_right] at hn
  simp only [Pi.sub_apply, sub_apply, velocityRHS_apply] at hp ⊢
  linear_combination hp + hn

/-- Grönwall comparison with a nonnegative integrable source. The bound
uses its total mass over the fixed interval. -/
theorem forced_comparison {q A p d f : ℝ → ℝ} {c : ℝ}
    (hq : ContinuousOn q (Icc 0 T)) (ha : IntegrableOn A (Icc 0 T)) (ha₀ : ∀ r, 0 ≤ A r)
    (hp : IntegrableOn p (Icc 0 T)) (hd : IntegrableOn d (Icc 0 T))
    (hf : IntegrableOn f (Icc 0 T)) (hf₀ : ∀ r, 0 ≤ f r)
    (he : ∀ s ∈ Icc 0 T, q s = c + 2 * (∫ r in (0:ℝ)..s, p r) + ν * ∫ r in (0:ℝ)..s, d r)
    (hle : (fun r => 2 * p r + ν * d r) ≤ᵐ[τ] (fun r => f r + A r * q r))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    q t ≤ Real.exp (∫ r in (0:ℝ)..t, A r) * (c + ∫ r in (0:ℝ)..T, f r) := by
  refine gronwall_majorant hq ha (Eventually.of_forall ha₀) (fun s hs => ?_) t ht
  have sub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hi {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 T)) : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hg.mono_set sub)
  have hpi := hi (g := fun r => 2 * p r) (hp.const_mul 2)
  have hdi := hi (g := fun r => ν * d r) (hd.const_mul ν)
  have hqi := hi (g := fun r => A r * q r) (ha.mul_continuousOn hq isCompact_Icc)
  have hm := intervalIntegral.integral_mono_ae_restrict hs.1 (hpi.add hdi) ((hi hf).add hqi)
    (hle.filter_mono (ae_mono (Measure.restrict_mono_set _ sub)))
  rw [intervalIntegral.integral_add hpi hdi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi hf) hqi] at hm
  have hf' : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.1.trans hs.2)).mpr hf
  have hsub := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall hf₀) hf'
  rw [he s hs, add_assoc, add_assoc c]
  exact add_le_add le_rfl (hm.trans (add_le_add hsub le_rfl))

namespace EnergyVelocity
variable {x y : H Ω} {F G : ℝ → H Ω}

set_option maxHeartbeats 1500000 in
/-- Stability in the energy norm for solutions with possibly different data
and prescribed external forces, at a fixed positive viscosity. -/
theorem forced_stability (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(a.U - b.U) t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..t, 1 + (4*K^2/ν)*‖b.w r‖^2) *
        (‖x-y‖^2 + ∫ r in (0:ℝ)..T, ‖F r - G r‖^2) := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have hT := ht.1.trans ht.2
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : (a.U - b.U) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (a.tangent s hs) (b.tangent s hs)
  have hx := (Solenoidal Ω).sub_mem (a.datum hT) (b.datum hT)
  have hd := dual_sub (E := X Ω) (a.dual l hf) (b.dual l hg)
  have hw := a.energy.sub b.energy
  let D := velocityRHS l ν F a.w - velocityRHS l ν G b.w
  have he := h.trajectory_power m (x-y) hx (a.w-b.w) D hd hw (a.U-b.U) hz
    (a.difference_agrees b) (a.difference_mode_forces b h m l hf hg)
  let A (r : ℝ) := 1 + (4*K^2/ν)*‖b.w r‖^2
  let d (r : ℝ) := ‖curl Ω (a.w r - b.w r)‖^2
  let q (r : ℝ) := ‖(a.U-b.U) r‖^2 + ν * (∫ s in (0:ℝ)..r, d s)
  have ha : IntegrableOn A (Icc 0 T) :=
    (integrable_const 1).add ((b.energy.integrable_norm_pow (by norm_num)).const_mul _)
  have ha₀ (r : ℝ) : 0 ≤ A r := by unfold A; positivity
  have hdi : IntegrableOn d (Icc 0 T) :=
    ((curl Ω).comp_memLp' hw).integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun r => ∫ s in (0:ℝ)..r, d s) (Icc 0 T) := by
      rw [← uIcc_of_le hT] at hdi ⊢
      exact intervalIntegral.continuousOn_primitive_interval hdi
    exact ((a.continuous.sub b.continuous).norm.pow 2).add (continuousOn_const.mul hc)
  have hfi : IntegrableOn (fun r => ‖F r - G r‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  refine forced_comparison (ν := ν) (c := ‖x-y‖^2) (p := fun r => D r (a.w r - b.w r)) (f := fun r => ‖F r - G r‖^2)
    hq ha ha₀ (power_integrable hd hw) hdi hfi
    (fun _ => sq_nonneg _) (fun s hs => congrArg (· + ν * ∫ r in (0:ℝ)..s, d r) (he s hs))
    ?_ t ht
  filter_upwards [a.difference_agrees b, ae_restrict_mem measurableSet_Icc] with r hr hrt
  have hn : 0 ≤ ∫ s in (0:ℝ)..r, d s :=
    intervalIntegral.integral_nonneg hrt.1 (fun _ _ => sq_nonneg _)
  dsimp only [q]
  rw [hr]
  exact (h.forced_difference_power l hν F G a.w b.w r).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hν.le hn)) (ha₀ r)))

end EnergyVelocity
end LocalizedBoundary
