module
public import Boundary.ForcedEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Stability of the transport term

Skew symmetry puts the spatial derivative on the reference velocity.
The two remaining velocities are differences, so the dissipation absorbs
one factor of their curl. In the comparison step we differentiate an
absolutely continuous majorant. The energy itself need only be continuous,
and the coefficient of the energy need only be integrable.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter Spatial
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane} {K ν T : ℝ}

theorem convectionForm_add_left (l : VelocityInterpolation Ω K) (u v w z : X Ω) :
    convectionForm l (u+v) w z = convectionForm l u w z + convectionForm l v w z := by
  simp only [convectionForm,l.row_add_left,inner_add_right,Finset.sum_add_distrib,neg_add]

/-- Cancellation leaves the stress of the difference acting on the reference velocity. -/
theorem Domain.transport_difference (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u v : X Ω) :
    convectionForm l v v (u-v) - convectionForm l u u (u-v) =
      convectionForm l (u-v) (u-v) v := by
  have hm := convectionForm_add_middle l u (u-v) v (u-v)
  rw [sub_add_cancel,l.convection_diagonal h,zero_add] at hm
  have ha := convectionForm_add_left l (u-v) v v (u-v)
  rw [sub_add_cancel,h.skew_transport l (u-v) v (u-v)] at ha
  rw [hm,ha]
  ring

theorem VelocityInterpolation.convection_power (l : VelocityInterpolation Ω K)
    (w v : X Ω) :
    convectionForm l w w v ≤ 2 * ‖v‖ * (K * ‖val Ω w‖ * ‖curl Ω w‖) := by
  have hb (i : Fin 2) : -⟪v.val i.succ,l.row i w w⟫_ℝ ≤
      ‖v‖ * (K * ‖val Ω w‖ * ‖curl Ω w‖) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact mul_le_mul (PiLp.norm_apply_le v.val i.succ) (l.stress_estimate i w le_rfl)
      (norm_nonneg _) (norm_nonneg _)
  rw [convectionForm,Fin.sum_univ_two,neg_add,two_mul,add_mul]
  exact add_le_add (hb 0) (hb 1)

/-- The coefficient in this estimate is independent of the Galerkin dimension. -/
theorem Domain.transport_stability (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (u v : X Ω) :
    2 * (convectionForm l v v (u-v) - convectionForm l u u (u-v)) ≤
      ν * ‖curl Ω (u-v)‖^2 + (4 * K^2 / ν) * ‖v‖^2 * ‖val Ω (u-v)‖^2 := by
  rw [h.transport_difference l]
  refine (mul_le_mul_of_nonneg_left (l.convection_power (u-v) v) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [sq_nonneg (ν * ‖curl Ω (u-v)‖ - 2 * K * ‖v‖ * ‖val Ω (u-v)‖)]

/-- The integral form of Grönwall's inequality with a measurable coefficient.
No differentiation of the function being estimated is needed. -/
theorem gronwall_majorant {q a : ℝ → ℝ} {c : ℝ}
    (hq : ContinuousOn q (Icc 0 T)) (ha : IntegrableOn a (Icc 0 T))
    (ha0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ a t)
    (hbound : ∀ t ∈ Icc 0 T, q t ≤ c + ∫ r in (0:ℝ)..t, a r * q r)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    q t ≤ Real.exp (∫ r in (0:ℝ)..t, a r) * c := by
  let P (s : ℝ) := ∫ r in (0:ℝ)..s, a r
  let F (s : ℝ) := c + ∫ r in (0:ℝ)..s, a r * q r
  let G (s : ℝ) := Real.exp (-P s) * F s
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable a volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (ha.mono_set hs)
  have hj : IntervalIntegrable (fun r => a r * q r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((ha.mul_continuousOn hq isCompact_Icc).mono_set hs)
  have hP : AbsolutelyContinuousOnInterval P 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG : AbsolutelyContinuousOnInterval G 0 t := by
    obtain ⟨B,hB⟩ := hP.neg.exists_bound
    obtain ⟨_,hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
      (by simp) (convex_Icc (-B) B) isCompact_Icc
    have hm : MapsTo (-P) (uIcc 0 t) (Icc (-B) B) := fun s h =>
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hB s h)
    exact (hL.comp_absolutelyContinuousOnInterval hm hP.neg).mul hF
  have hdec : G t ≤ G 0 := by
    rw [← sub_nonpos,← hG.integral_deriv_eq_sub,intervalIntegral.integral_of_le ht.1]
    apply integral_nonpos_of_ae
    have hsub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ha0.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)),
      ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_of_ae hj.ae_hasDerivAt_integral] with s hs' hn h₁ h₂
    have hu : s ∈ uIcc (0:ℝ) t := by rw [uIcc_of_le ht.1]; exact Ioc_subset_Icc_self hs'
    have hd : HasDerivAt P (a s) s := h₁ hu 0 left_mem_uIcc
    have he : HasDerivAt F (a s * q s) s := (h₂ hu 0 left_mem_uIcc).const_add c
    have hdG : HasDerivAt G (Real.exp (-P s) * (a s * (q s - F s))) s := by
      apply (hd.neg.exp.mul he).congr_deriv
      simp only [Pi.neg_apply]
      ring
    rw [hdG.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hbound s (hsub hs'))))
  have he : G 0 = c := by simp [G,P,F]
  rw [he] at hdec
  refine (hbound t ht).trans ?_
  have hh := mul_le_mul_of_nonneg_left hdec (Real.exp_pos (P t)).le
  simpa only [G,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] using hh

/-- The energy increment inequality gives an explicit comparison at each time. -/
theorem gronwall_increment {q a : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 T)) (_hq0 : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (ha : IntegrableOn a (Icc 0 T)) (ha0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ a t)
    (hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → q t - q s ≤ ∫ r in s..t, a r * q r)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    q t ≤ Real.exp (∫ r in (0:ℝ)..t, a r) * q 0 := by
  refine gronwall_majorant hq ha ha0 (fun r hr => ?_) t ht
  linarith only [hinc 0 ⟨le_rfl,hr.1.trans hr.2⟩ r hr hr.1]

end LocalizedBoundary
