module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports
public import FlowAnalysis.Mean
public import FlowAnalysis.VisitingWeight

@[expose] public section

/-!
# Constructing a control along characteristics

The time weights are interval integrals. Given a family of invertible
fundamental operators solving the homogeneous ODE, we derive the
inhomogeneous equation, its endpoint identities and operator norm bounds.
The Eulerian statement assumes differentiability of the pulled-back field
in space and time. Higher Sobolev estimates require additional flow bounds.
-/

open MeasureTheory Set

namespace FlowAnalysis.CharacteristicControl

noncomputable section

section Weight

/-- The actual accumulated control weight. -/
def cumulativeWeight (κ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, κ r

@[simp] theorem cumulativeWeight_zero (κ : ℝ → ℝ) : cumulativeWeight κ 0 = 0 := by
  simp [cumulativeWeight]

/-- The fundamental theorem of calculus for the weight used by the construction. -/
theorem cumulativeWeight_hasDerivAt {κ : ℝ → ℝ} (hκ : Continuous κ) (t : ℝ) :
    HasDerivAt (cumulativeWeight κ) (κ t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable 0 t)
    hκ.aestronglyMeasurable.stronglyMeasurableAtFilter hκ.continuousAt

/-- A nonnegative continuous cutoff that is positive somewhere on the visited
time interval gives a strictly positive denominator. -/
theorem cumulativeWeight_pos {κ : ℝ → ℝ} (hκ : Continuous κ) {T : ℝ}
    (hT : 0 < T) (hn : ∀ t ∈ Ioc 0 T, 0 ≤ κ t)
    (hp : ∃ t ∈ Icc 0 T, 0 < κ t) : 0 < cumulativeWeight κ T := by
  exact intervalIntegral.integral_pos hT hκ.continuousOn hn hp

theorem cumulativeWeight_eq_zero_of_vanish {κ : ℝ → ℝ} {t : ℝ}
    (hκ : ∀ r ∈ uIcc 0 t, κ r = 0) : cumulativeWeight κ t = 0 := by
  have hi : (∫ r in (0 : ℝ)..t, κ r) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr hκ
  simpa [cumulativeWeight] using hi

/-- A cutoff which vanishes after `t` has already accumulated its final weight. -/
theorem cumulativeWeight_eq_final_of_vanish {κ : ℝ → ℝ} (hκ : Continuous κ)
    {t T : ℝ} (hz : ∀ r ∈ uIcc t T, κ r = 0) :
    cumulativeWeight κ t = cumulativeWeight κ T := by
  have hi : (∫ r in t..T, κ r) = 0 := by
    have he : (∫ r in t..T, κ r) = ∫ _ in t..T, (0 : ℝ) :=
      intervalIntegral.integral_congr hz
    simpa using he
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hκ.intervalIntegrable 0 t) (hκ.intervalIntegrable t T)
  simpa [cumulativeWeight, hi] using ha

/-- Between the endpoints the normalized nonnegative weight belongs to `[0,1]`. -/
theorem normalizedWeight_mem_Icc {κ : ℝ → ℝ} (hκ : Continuous κ) {t T : ℝ}
    (ht : t ∈ Icc 0 T) (hn : ∀ r ∈ Icc 0 T, 0 ≤ κ r)
    (hc : 0 < cumulativeWeight κ T) :
    cumulativeWeight κ t / cumulativeWeight κ T ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ cumulativeWeight κ t := by
    exact intervalIntegral.integral_nonneg ht.1 (fun r hr => hn r ⟨hr.1, hr.2.trans ht.2⟩)
  have htail : 0 ≤ ∫ r in t..T, κ r :=
    intervalIntegral.integral_nonneg ht.2 (fun r hr => hn r ⟨ht.1.trans hr.1, hr.2⟩)
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hκ.intervalIntegrable 0 t) (hκ.intervalIntegrable t T)
  have hle : cumulativeWeight κ t ≤ cumulativeWeight κ T := by
    unfold cumulativeWeight
    linarith
  exact ⟨div_nonneg hp hc.le, (div_le_one hc).2 hle⟩

end Weight

section Construction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The endpoint error transported back by the genuine inverse fundamental map. -/
def endpointDisplacement (C : ℝ → V ≃L[ℝ] V) (T : ℝ) (v₀ v₁ : V) : V :=
  (C T).symm v₁ - v₀

/-- The explicit controlled state along a characteristic. -/
def rawPath (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V) (t : ℝ) : V :=
  C t (v₀ + (cumulativeWeight κ t / cumulativeWeight κ T) • endpointDisplacement C T v₀ v₁)

/-- The corresponding explicit control along the same characteristic. -/
def rawControl (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V) (t : ℝ) : V :=
  (κ t / cumulativeWeight κ T) • C t (endpointDisplacement C T v₀ v₁)

theorem rawPath_initial (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V)
    (hC : C 0 = ContinuousLinearEquiv.refl ℝ V) : rawPath C κ T v₀ v₁ 0 = v₀ := by
  simp [rawPath, hC]

theorem rawPath_final (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V)
    (hc : cumulativeWeight κ T ≠ 0) : rawPath C κ T v₀ v₁ T = v₁ := by
  simp [rawPath, hc, endpointDisplacement]

/-- Differentiating the constructed path gives the controlled ODE.
Only the homogeneous fundamental-operator ODE is assumed. -/
theorem rawPath_hasDerivAt (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (A : ℝ → V →L[ℝ] V) (t : ℝ) (hκ : Continuous κ)
    (hC : HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t) :
    HasDerivAt (rawPath C κ T v₀ v₁)
      (-(A t) (rawPath C κ T v₀ v₁ t) + rawControl C κ T v₀ v₁ t) t := by
  have hw := ((cumulativeWeight_hasDerivAt hκ t).div_const
    (cumulativeWeight κ T)).smul_const (endpointDisplacement C T v₀ v₁)
  have hp := (hasDerivAt_const t v₀).add hw
  unfold rawPath rawControl
  simpa [ContinuousLinearMap.comp_apply] using hC.clm_apply hp

theorem rawPath_controlled_equation (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (A : ℝ → V →L[ℝ] V) (t : ℝ) (hκ : Continuous κ)
    (hC : HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t) :
    deriv (rawPath C κ T v₀ v₁) t + A t (rawPath C κ T v₀ v₁ t) =
      rawControl C κ T v₀ v₁ t := by
  rw [(rawPath_hasDerivAt C κ T v₀ v₁ A t hκ hC).deriv]
  abel

theorem rawControl_eq_zero_of_cutoff_zero (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T : ℝ) (v₀ v₁ : V) {t : ℝ} (hκ : κ t = 0) : rawControl C κ T v₀ v₁ t = 0 := by
  simp [rawControl, hκ]

theorem rawControl_support_subset (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T : ℝ) (v₀ v₁ : V) : Function.support (rawControl C κ T v₀ v₁) ⊆ Function.support κ := by
  intro t ht
  change rawControl C κ T v₀ v₁ t ≠ 0 at ht
  change κ t ≠ 0
  intro hz
  exact ht (rawControl_eq_zero_of_cutoff_zero C κ T v₀ v₁ hz)

theorem rawControl_tsupport_subset (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T : ℝ) (v₀ v₁ : V) : tsupport (rawControl C κ T v₀ v₁) ⊆ tsupport κ := by
  exact closure_mono (rawControl_support_subset C κ T v₀ v₁)

theorem rawPath_eq_initial_of_vanish (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T : ℝ) (v₀ v₁ : V) {t : ℝ} (hC : C t = ContinuousLinearEquiv.refl ℝ V)
    (hκ : ∀ r ∈ uIcc 0 t, κ r = 0) : rawPath C κ T v₀ v₁ t = v₀ := by
  simp [rawPath, hC, cumulativeWeight_eq_zero_of_vanish hκ]

theorem rawPath_eq_final_of_vanish (C : ℝ → V ≃L[ℝ] V) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (T : ℝ) (v₀ v₁ : V) {t : ℝ} (hC : C t = C T)
    (hz : ∀ r ∈ uIcc t T, κ r = 0) (hc : cumulativeWeight κ T ≠ 0) :
    rawPath C κ T v₀ v₁ t = v₁ := by
  simp [rawPath, hC, cumulativeWeight_eq_final_of_vanish hκ hz, hc,
    endpointDisplacement]

/-- The entire construction is linear in the pair of endpoint values. -/
theorem rawPath_add (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ w₀ w₁ : V) (t : ℝ) :
    rawPath C κ T (v₀ + w₀) (v₁ + w₁) t =
      rawPath C κ T v₀ v₁ t + rawPath C κ T w₀ w₁ t := by
  simp only [rawPath, endpointDisplacement, map_add, smul_sub, smul_add, map_sub,
    map_smul]
  abel

theorem rawPath_smul (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (t a : ℝ) :
    rawPath C κ T (a • v₀) (a • v₁) t = a • rawPath C κ T v₀ v₁ t := by
  simp only [rawPath, endpointDisplacement, map_smul, ← smul_sub]
  rw [smul_comm (cumulativeWeight κ t / cumulativeWeight κ T) a]
  simp only [← smul_add, map_smul]

theorem rawControl_add (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ w₀ w₁ : V) (t : ℝ) :
    rawControl C κ T (v₀ + w₀) (v₁ + w₁) t =
      rawControl C κ T v₀ v₁ t + rawControl C κ T w₀ w₁ t := by
  simp only [rawControl, endpointDisplacement, map_add, map_sub, smul_add, smul_sub]
  abel

theorem rawControl_smul (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (t a : ℝ) :
    rawControl C κ T (a • v₀) (a • v₁) t = a • rawControl C κ T v₀ v₁ t := by
  simp only [rawControl, endpointDisplacement, map_smul, ← smul_sub]
  exact smul_comm _ _ _

theorem endpointDisplacement_norm_le (C : ℝ → V ≃L[ℝ] V) (T : ℝ) (v₀ v₁ : V) :
    ‖endpointDisplacement C T v₀ v₁‖ ≤ ‖((C T).symm : V →L[ℝ] V)‖ * ‖v₁‖ + ‖v₀‖ := by
  exact (norm_sub_le _ _).trans
    (add_le_add (((C T).symm : V →L[ℝ] V).le_opNorm v₁) le_rfl)

theorem rawPath_norm_le (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (t : ℝ) :
    ‖rawPath C κ T v₀ v₁ t‖ ≤ ‖(C t : V →L[ℝ] V)‖ *
      (‖v₀‖ + |cumulativeWeight κ t / cumulativeWeight κ T| * ‖endpointDisplacement C T v₀ v₁‖) := by
  refine ((C t : V →L[ℝ] V).le_opNorm _).trans ?_
  gcongr
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le v₀
    ((cumulativeWeight κ t / cumulativeWeight κ T) • endpointDisplacement C T v₀ v₁)

theorem rawControl_norm_le (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T : ℝ)
    (v₀ v₁ : V) (t : ℝ) :
    ‖rawControl C κ T v₀ v₁ t‖ ≤ |κ t / cumulativeWeight κ T| *
      ‖(C t : V →L[ℝ] V)‖ * ‖endpointDisplacement C T v₀ v₁‖ := by
  dsimp [rawControl]
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((C t : V →L[ℝ] V).le_opNorm _) (abs_nonneg _)

/-- In the positive-cutoff case the state bound has no large normalized-weight
factor and depends only on the two endpoint values and fixed fundamental maps. -/
theorem rawPath_norm_le_endpoints (C : ℝ → V ≃L[ℝ] V) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (T : ℝ) (v₀ v₁ : V) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hn : ∀ r ∈ Icc 0 T, 0 ≤ κ r)
    (hc : 0 < cumulativeWeight κ T) :
    ‖rawPath C κ T v₀ v₁ t‖ ≤ ‖(C t : V →L[ℝ] V)‖ *
      (2 * ‖v₀‖ + ‖((C T).symm : V →L[ℝ] V)‖ * ‖v₁‖) := by
  have hw := normalizedWeight_mem_Icc hκ ht hn hc
  refine (rawPath_norm_le C κ T v₀ v₁ t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [abs_of_nonneg hw.1]
  have hd := endpointDisplacement_norm_le C T v₀ v₁
  have hm := mul_le_of_le_one_left (norm_nonneg (endpointDisplacement C T v₀ v₁)) hw.2
  linarith

theorem rawControl_norm_le_endpoints (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T : ℝ) (v₀ v₁ : V) (t : ℝ) :
    ‖rawControl C κ T v₀ v₁ t‖ ≤ |κ t / cumulativeWeight κ T| *
      ‖(C t : V →L[ℝ] V)‖ * (‖((C T).symm : V →L[ℝ] V)‖ * ‖v₁‖ + ‖v₀‖) := by
  exact (rawControl_norm_le C κ T v₀ v₁ t).trans
    (mul_le_mul_of_nonneg_left (endpointDisplacement_norm_le C T v₀ v₁)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)))

/-- A continuous linear map in the endpoint pair, not merely separate algebraic
linearity assertions.  This is a pointwise-in-time operator. -/
def endpointDisplacementOperator (C : ℝ → V ≃L[ℝ] V) (T : ℝ) : (V × V) →L[ℝ] V :=
  ((C T).symm : V →L[ℝ] V).comp (ContinuousLinearMap.snd ℝ V V) -
    ContinuousLinearMap.fst ℝ V V

def rawPathOperator (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T t : ℝ) : (V × V) →L[ℝ] V :=
  (C t : V →L[ℝ] V).comp (ContinuousLinearMap.fst ℝ V V +
    (cumulativeWeight κ t / cumulativeWeight κ T) • endpointDisplacementOperator C T)

def rawControlOperator (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ) (T t : ℝ) : (V × V) →L[ℝ] V :=
  (κ t / cumulativeWeight κ T) •
    (C t : V →L[ℝ] V).comp (endpointDisplacementOperator C T)

@[simp] theorem rawPathOperator_apply (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T t : ℝ) (v₀ v₁ : V) : rawPathOperator C κ T t (v₀, v₁) = rawPath C κ T v₀ v₁ t := rfl

@[simp] theorem rawControlOperator_apply (C : ℝ → V ≃L[ℝ] V) (κ : ℝ → ℝ)
    (T t : ℝ) (v₀ v₁ : V) : rawControlOperator C κ T t (v₀, v₁) = rawControl C κ T v₀ v₁ t := rfl

/-- Zero coefficients force the fundamental map to be constant on each convex
time interval.  This derives the plateau property from the homogeneous ODE. -/
theorem fundamentalOperator_const_of_coefficient_zero (C : ℝ → V ≃L[ℝ] V)
    (A : ℝ → V →L[ℝ] V) {S : Set ℝ} (hS : Convex ℝ S)
    (hC : ∀ t ∈ S, HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t)
    (hA : ∀ t ∈ S, A t = 0) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : C a = C b := by
  have hd : ∀ t ∈ S, HasDerivWithinAt (fun s => (C s : V →L[ℝ] V)) 0 S t := by
    intro t ht
    simpa only [hA t ht, ContinuousLinearMap.zero_comp, neg_zero] using
      (hC t ht).hasDerivWithinAt
  have hn := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => (show ‖(0 : V →L[ℝ] V)‖ ≤ (0 : ℝ) by simp)) ha hb
  have he : (C b : V →L[ℝ] V) = (C a : V →L[ℝ] V) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    simp only [zero_mul] at hn
    exact le_antisymm hn (norm_nonneg _)
  exact ContinuousLinearEquiv.coe_injective he.symm

/-- The initial plateau follows from vanishing coefficients and cutoff,
without assuming that the fundamental operator is already constant. -/
theorem rawPath_initial_plateau (C : ℝ → V ≃L[ℝ] V) (A : ℝ → V →L[ℝ] V)
    (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V) {S : Set ℝ} (hS : Convex ℝ S)
    (hC : ∀ t ∈ S, HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t)
    (hA : ∀ t ∈ S, A t = 0) (hC0 : C 0 = ContinuousLinearEquiv.refl ℝ V)
    (h0 : 0 ∈ S) {t : ℝ} (ht : t ∈ S) (hκ : ∀ r ∈ uIcc 0 t, κ r = 0) :
    rawPath C κ T v₀ v₁ t = v₀ := by
  apply rawPath_eq_initial_of_vanish C κ T v₀ v₁ _ hκ
  exact (fundamentalOperator_const_of_coefficient_zero C A hS hC hA ht h0).trans hC0

/-- The final plateau follows from the same homogeneous ODE calculation. -/
theorem rawPath_final_plateau (C : ℝ → V ≃L[ℝ] V) (A : ℝ → V →L[ℝ] V)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (T : ℝ) (v₀ v₁ : V) {S : Set ℝ}
    (hS : Convex ℝ S)
    (hC : ∀ t ∈ S, HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t)
    (hA : ∀ t ∈ S, A t = 0) (hT : T ∈ S) {t : ℝ} (ht : t ∈ S)
    (hz : ∀ r ∈ uIcc t T, κ r = 0) (hc : cumulativeWeight κ T ≠ 0) :
    rawPath C κ T v₀ v₁ t = v₁ := by
  exact rawPath_eq_final_of_vanish C hκ T v₀ v₁
    (fundamentalOperator_const_of_coefficient_zero C A hS hC hA ht hT) hz hc

/-- An actual Gronwall estimate for the fundamental operator, obtained from
the bound on the homogeneous coefficient. -/
theorem fundamentalOperator_norm_le_exp (C : ℝ → V ≃L[ℝ] V)
    (A : ℝ → V →L[ℝ] V) (a b M : ℝ)
    (hC : ∀ t ∈ Icc a b, HasDerivAt (fun s => (C s : V →L[ℝ] V))
      (-(A t).comp (C t : V →L[ℝ] V)) t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(C t : V →L[ℝ] V)‖ ≤ ‖(C a : V →L[ℝ] V)‖ * Real.exp (M * (t - a)) := by
  have hcont : ContinuousOn (fun s => (C s : V →L[ℝ] V)) (Icc a b) :=
    fun s hs => (hC s hs).continuousAt.continuousWithinAt
  have hb : ∀ s ∈ Ico a b, ‖-(A s).comp (C s : V →L[ℝ] V)‖ ≤
      M * ‖(C s : V →L[ℝ] V)‖ + 0 := by
    intro s hs
    rw [norm_neg, add_zero]
    exact ((A s).opNorm_comp_le (C s : V →L[ℝ] V)).trans
      (mul_le_mul_of_nonneg_right (hA s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs => (hC s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (le_refl ‖(C a : V →L[ℝ] V)‖) hb t ht
  simpa only [gronwallBound_ε0] using hg

end Construction

section EulerianPullback

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The spatial cutoff evaluated on a genuine invertible trajectory map. -/
def trajectoryCutoff (flow : ℝ → X ≃ X) (κ : ℝ → X → ℝ) (ξ : X) (t : ℝ) : ℝ :=
  κ t (flow t ξ)

/-- Pull back the explicit characteristic state by the inverse flow. -/
def eulerianRawPath (flow : ℝ → X ≃ X) (C : X → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V) (t : ℝ) (x : X) : V :=
  let ξ := (flow t).symm x
  rawPath (C ξ) (trajectoryCutoff flow κ ξ) T (v₀ ξ) (v₁ (flow T ξ)) t

def eulerianRawControl (flow : ℝ → X ≃ X) (C : X → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V) (t : ℝ) (x : X) : V :=
  let ξ := (flow t).symm x
  rawControl (C ξ) (trajectoryCutoff flow κ ξ) T (v₀ ξ) (v₁ (flow T ξ)) t

@[simp] theorem eulerianRawPath_along_flow (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (t : ℝ) (ξ : X) :
    eulerianRawPath flow C κ T v₀ v₁ t (flow t ξ) =
      rawPath (C ξ) (trajectoryCutoff flow κ ξ) T (v₀ ξ) (v₁ (flow T ξ)) t := by
  simp only [eulerianRawPath, Equiv.symm_apply_apply]

@[simp] theorem eulerianRawControl_along_flow (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (t : ℝ) (ξ : X) :
    eulerianRawControl flow C κ T v₀ v₁ t (flow t ξ) =
      rawControl (C ξ) (trajectoryCutoff flow κ ξ) T (v₀ ξ) (v₁ (flow T ξ)) t := by
  simp only [eulerianRawControl, Equiv.symm_apply_apply]

theorem eulerianRawPath_initial (flow : ℝ → X ≃ X) (C : X → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (hflow : flow 0 = Equiv.refl X) (hC : ∀ ξ, C ξ 0 = ContinuousLinearEquiv.refl ℝ V)
    (x : X) : eulerianRawPath flow C κ T v₀ v₁ 0 x = v₀ x := by
  simpa only [eulerianRawPath, hflow, Equiv.refl_symm, Equiv.refl_apply] using
    rawPath_initial (C x) (trajectoryCutoff flow κ x) T (v₀ x) (v₁ (flow T x)) (hC x)

theorem eulerianRawPath_final (flow : ℝ → X ≃ X) (C : X → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (x : X) : eulerianRawPath flow C κ T v₀ v₁ T x = v₁ x := by
  dsimp only [eulerianRawPath]
  rw [rawPath_final _ _ _ _ _ (hc _), Equiv.apply_symm_apply]

theorem eulerianRawControl_eq_zero_of_cutoff_zero (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    {t : ℝ} {x : X} (hκ : κ t x = 0) : eulerianRawControl flow C κ T v₀ v₁ t x = 0 := by
  unfold eulerianRawControl
  apply rawControl_eq_zero_of_cutoff_zero
  simpa only [trajectoryCutoff, Equiv.apply_symm_apply] using hκ

theorem eulerianRawControl_support_subset (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (t : ℝ) : Function.support (eulerianRawControl flow C κ T v₀ v₁ t) ⊆ Function.support (κ t) := by
  intro x hx
  change eulerianRawControl flow C κ T v₀ v₁ t x ≠ 0 at hx
  change κ t x ≠ 0
  intro hz
  exact hx (eulerianRawControl_eq_zero_of_cutoff_zero flow C κ T v₀ v₁ hz)

theorem eulerianRawControl_tsupport_subset [TopologicalSpace X] (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (t : ℝ) : tsupport (eulerianRawControl flow C κ T v₀ v₁ t) ⊆ tsupport (κ t) :=
  closure_mono (eulerianRawControl_support_subset flow C κ T v₀ v₁ t)

/-- The Eulerian definitions obey the constructed ODE when evaluated along
the actual trajectory; no differentiability of the inverse flow is used here. -/
theorem eulerianRawPath_along_flow_hasDerivAt (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (κ : ℝ → X → ℝ) (T : ℝ) (v₀ v₁ : X → V)
    (A : ℝ → X → V →L[ℝ] V) (t : ℝ) (ξ : X)
    (hκ : Continuous (trajectoryCutoff flow κ ξ))
    (hC : HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A t (flow t ξ)).comp (C ξ t : V →L[ℝ] V)) t) :
    HasDerivAt (fun s => eulerianRawPath flow C κ T v₀ v₁ s (flow s ξ))
      (-(A t (flow t ξ)) (eulerianRawPath flow C κ T v₀ v₁ t (flow t ξ)) +
        eulerianRawControl flow C κ T v₀ v₁ t (flow t ξ)) t := by
  simpa only [eulerianRawPath_along_flow, eulerianRawControl_along_flow] using
    rawPath_hasDerivAt (C ξ) (trajectoryCutoff flow κ ξ) T
      (v₀ ξ) (v₁ (flow T ξ)) (fun s => A s (flow s ξ)) t hκ hC

end EulerianPullback

section VisitingWeightBridge

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The characteristic denominator and the visiting construction use the
same actual integral, with no compatibility axiom between the two modules. -/
theorem cumulativeWeight_eq_visitingWeight (flow : ℝ → X ≃ X)
    (θ : ℝ → ℝ) (χ : X → ℝ) (ξ : X) :
    cumulativeWeight (trajectoryCutoff flow (fun t x => θ t * χ x) ξ) 1 =
      FlowAnalysis.VisitingWeight.weight (fun t x => flow t x) θ χ ξ := rfl

/-- The compact visiting theorem supplies one positive denominator bound for
every characteristic in the explicit control construction. -/
theorem uniform_visiting_denominator [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (flow : ℝ → X ≃ X) (θ : ℝ → ℝ) (χ : X → ℝ)
    (hflow : Continuous (fun q : ℝ × X => flow q.1 q.2))
    (hθ : Continuous θ) (hχ : Continuous χ)
    (hθnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hvisit : ∀ ξ, ∃ t ∈ Ioo (0 : ℝ) 1, 0 < θ t ∧ χ (flow t ξ) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ,
      δ ≤ cumulativeWeight (trajectoryCutoff flow (fun t x => θ t * χ x) ξ) 1 := by
  exact FlowAnalysis.VisitingWeight.exists_uniform_positive_weight
    (fun t x => flow t x) θ χ hflow hθ hχ hθnonneg hχnonneg hvisit

/-- Uniform visiting positivity removes all denominator hypotheses from the
endpoint identity for the constructed Eulerian control. -/
theorem eulerianRawPath_final_of_uniform_visiting_bound (flow : ℝ → X ≃ X)
    (C : X → ℝ → V ≃L[ℝ] V) (θ : ℝ → ℝ) (χ : X → ℝ) (v₀ v₁ : X → V)
    {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ ξ, δ ≤ FlowAnalysis.VisitingWeight.weight (fun t x => flow t x) θ χ ξ)
    (x : X) : eulerianRawPath flow C (fun t x => θ t * χ x) 1 v₀ v₁ 1 x = v₁ x := by
  apply eulerianRawPath_final
  intro ξ
  rw [cumulativeWeight_eq_visitingWeight]
  exact FlowAnalysis.VisitingWeight.weight_ne_zero_of_uniform_bound
    (fun t x => flow t x) θ χ hδ hbound ξ

theorem eulerianRawPath_final_of_visits [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (flow : ℝ → X ≃ X) (C : X → ℝ → V ≃L[ℝ] V)
    (θ : ℝ → ℝ) (χ : X → ℝ) (v₀ v₁ : X → V)
    (hflow : Continuous (fun q : ℝ × X => flow q.1 q.2))
    (hθ : Continuous θ) (hχ : Continuous χ)
    (hθnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hvisit : ∀ ξ, ∃ t ∈ Ioo (0 : ℝ) 1, 0 < θ t ∧ χ (flow t ξ) = 1)
    (x : X) : eulerianRawPath flow C (fun t x => θ t * χ x) 1 v₀ v₁ 1 x = v₁ x := by
  obtain ⟨δ, hδ, hbound⟩ := FlowAnalysis.VisitingWeight.exists_uniform_positive_weight
    (fun t x => flow t x) θ χ hflow hθ hχ hθnonneg hχnonneg hvisit
  exact eulerianRawPath_final_of_uniform_visiting_bound flow C θ χ v₀ v₁ hδ hbound x

end VisitingWeightBridge

section ChainRule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual spacetime chain rule identifies the characteristic derivative
with time derivative plus directional spatial derivative. -/
theorem transport_equation_of_characteristic
    (Y : ℝ × E → V) (X : ℝ → E) (t : ℝ) (u : E) (A : V →L[ℝ] V) (h : V)
    (D : (ℝ × E) →L[ℝ] V) (hY : HasFDerivAt Y D (t, X t))
    (hX : HasDerivAt X u t)
    (hchar : HasDerivAt (fun s => Y (s, X s)) (-(A (Y (t, X t))) + h) t) :
    D (1, 0) + D (0, u) + A (Y (t, X t)) = h := by
  have hcomp := hY.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hX)
  have he : D (1, u) = -(A (Y (t, X t))) + h :=
    hcomp.unique hchar
  have hs : ((1 : ℝ), u) = (1, (0 : E)) + (0, u) := by simp
  rw [hs, map_add] at he
  rw [he]
  abel

/-- The preceding chain-rule identity written with actual partial derivatives,
as they appear in the Eulerian transport equation. -/
theorem transport_partial_derivatives_of_characteristic
    (Y : ℝ × E → V) (X : ℝ → E) (t : ℝ) (u : E) (A : V →L[ℝ] V) (h : V)
    (D : (ℝ × E) →L[ℝ] V) (hY : HasFDerivAt Y D (t, X t))
    (hX : HasDerivAt X u t)
    (hchar : HasDerivAt (fun s => Y (s, X s)) (-(A (Y (t, X t))) + h) t) :
    deriv (fun s => Y (s, X t)) t + fderiv ℝ (fun x => Y (t, x)) (X t) u +
      A (Y (t, X t)) = h := by
  have ht := hY.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (X t)))
  have hx := hY.comp (X t)
    ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
  dsimp only [Function.comp_def, id_eq] at ht hx
  rw [ht.deriv, hx.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using
    transport_equation_of_characteristic Y X t u A h D hY hX hchar

/-- The completely constructed raw field satisfies the genuine Eulerian
equation whenever its spacetime differentiability and the flow ODE hold.
The characteristic equation and endpoint-matching formula are not hypotheses. -/
theorem eulerianRawPath_transport_equation (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (A : ℝ → E → V →L[ℝ] V) (U : ℝ → E → E) (t : ℝ) (ξ : E)
    (D : (ℝ × E) →L[ℝ] V)
    (hY : HasFDerivAt (fun q : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ q.1 q.2)
      D (t, flow t ξ))
    (hflow : HasDerivAt (fun s => flow s ξ) (U t (flow t ξ)) t)
    (hκ : Continuous (trajectoryCutoff flow κ ξ))
    (hC : HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A t (flow t ξ)).comp (C ξ t : V →L[ℝ] V)) t) :
    deriv (fun s => eulerianRawPath flow C κ T v₀ v₁ s (flow t ξ)) t +
      fderiv ℝ (eulerianRawPath flow C κ T v₀ v₁ t) (flow t ξ) (U t (flow t ξ)) +
      A t (flow t ξ) (eulerianRawPath flow C κ T v₀ v₁ t (flow t ξ)) =
      eulerianRawControl flow C κ T v₀ v₁ t (flow t ξ) := by
  exact transport_partial_derivatives_of_characteristic
    (fun q : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ q.1 q.2)
    (fun s => flow s ξ) t (U t (flow t ξ)) (A t (flow t ξ))
    (eulerianRawControl flow C κ T v₀ v₁ t (flow t ξ)) D hY hflow
    (eulerianRawPath_along_flow_hasDerivAt flow C κ T v₀ v₁ A t ξ hκ hC)

end ChainRule

end

end FlowAnalysis.CharacteristicControl
