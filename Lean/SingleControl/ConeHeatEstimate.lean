module
public import SingleControl.ConeHeatIntegral

/-! # Uniqueness for the time-integrated derivative equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ℝ → E}
  {D D' : ℝ → E →L[ℝ] X} {F : ℝ → X}

theorem prim_bound (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖prim u t‖^2 ≤ T * ∫ r in Ioc (0:ℝ) t, ‖u r‖^2 := by
  have hm := c_mem (hu.mono (Icc_subset_Icc_right ht.2))
  let U := hm.toLp u
  have he : prim u t = ∫ s in (0:ℝ)..t, U s := by
    rw [prim,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      hm.coeFn_toLp.symm)
  have hn : ‖U‖^2 = ∫ r in Ioc (0:ℝ) t, ‖u r‖^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq,← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun _ h => congrArg (fun z : E => ‖z‖^2) h)
  rw [he,← hn]
  have h := GalerkinTime.norm_intervalIntegral_coeFn_L2_restrict_Icc_le U
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sub_zero,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)

private lemma pair_bound (A B : E →L[ℝ] X) (x : E) (y : X) (hT : 0 ≤ T) :
    ‖A x-y‖^2 + T*‖B x‖^2 ≤ (2*‖A‖^2 + 2 + T*‖B‖^2) * (‖x‖^2+‖y‖^2) := by
  have ha := (norm_sub_le (A x) y).trans (add_le_add_left (A.le_opNorm _) _)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2) hT
  have hc := mul_nonneg (show 0 ≤ 2*‖A‖^2+T*‖B‖^2 by positivity) (sq_nonneg ‖y‖)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,hb,hc,
    sq_nonneg (‖A‖*‖x‖-‖y‖),sq_nonneg ‖x‖]

/-- An extra integrated error occurs when the drift varies in time.
Including it in the energy leaves a homogeneous Grönwall estimate. -/
theorem zero_of_flux (hT : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T)) (hd : ContinuousOn D (Icc 0 T))
    (hd' : ContinuousOn D' (Icc 0 T))
    (he : ∀ s ∈ Icc 0 T, F s = D s (u s) - prim (fun r => D' r (u r)) s)
    (hb : ∀ s ∈ Icc 0 T, ‖u s‖^2 ≤ ∫ r in Ioc (0:ℝ) s, ‖F r‖^2)
    (ht : t ∈ Icc 0 T) : u t = 0 := by
  let V := fun r => D' r (u r)
  let q := fun r => ‖u r‖^2 + ‖prim V r‖^2
  let A := fun r => 2*‖D r‖^2 + 2 + T*‖D' r‖^2
  have hv : ContinuousOn V (Icc 0 T) := hd'.clm_apply hu
  have hq : ContinuousOn q (Icc 0 T) :=
    (hu.norm.pow 2).add ((prim_cont hT hv.integrableOn_Icc).norm.pow 2)
  have ha : ContinuousOn A (Icc 0 T) := ((continuousOn_const.mul
    (hd.norm.pow 2)).add continuousOn_const).add (continuousOn_const.mul (hd'.norm.pow 2))
  have ha₀ (r : ℝ) : 0 ≤ A r := by unfold A; positivity
  have hh (s : ℝ) (hs : s ∈ Icc 0 T) : q s ≤ 0 + ∫ r in (0:ℝ)..s, A r * q r := by
    have sub : Ioc 0 s ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    rw [zero_add,intervalIntegral.integral_of_le hs.1]
    refine (add_le_add (hb s hs) (prim_bound hv hs)).trans ?_
    have hF' : IntegrableOn (fun r => ‖F r‖^2) (Ioc 0 s) :=
      (hf.norm.pow 2).integrableOn_Icc.mono_set sub
    have hV' : IntegrableOn (fun r => T * ‖V r‖^2) (Ioc 0 s) :=
      ((hv.norm.pow 2).integrableOn_Icc.mono_set sub).const_mul T
    rw [← integral_const_mul,← integral_add hF' hV']
    apply setIntegral_mono_on _ _ measurableSet_Ioc
    · intro r hr
      rw [he r (sub hr)]
      exact pair_bound (D r) (D' r) (u r) (prim V r) hT
    · exact hF'.add hV'
    · exact (ha.mul hq).integrableOn_Icc.mono_set sub
  have h := gronwall_majorant hq ha.integrableOn_Icc (Eventually.of_forall ha₀) hh t ht
  rw [mul_zero] at h
  unfold q at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u t),sq_nonneg ‖prim V t‖])

end SingleControl.Cone.Passive
