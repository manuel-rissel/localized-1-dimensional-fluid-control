module
public import SingleControl.ConeChange
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FieldSimp

/-! # Smooth transitions and the first strip -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Transition

/-- A specific smooth transition density supported on the unit interval. -/
def bump (x : ℝ) := expNegInvGlue x * expNegInvGlue (1-x)

theorem bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < bump x :=
  mul_pos (expNegInvGlue.pos_of_pos hx.1) (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2))

theorem bump_mass : 0 < ∫ x in (0:ℝ)..1, bump x :=
  intervalIntegral.integral_pos zero_lt_one bump_smooth.continuous.continuousOn
    (fun x _ => bump_nonneg x) ⟨1/2,by norm_num,bump_pos (by norm_num)⟩

def ψ (x : ℝ) := bump x / ∫ y in (0:ℝ)..1, bump y

theorem smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := bump_smooth.div_const _

theorem nonneg (x : ℝ) : 0 ≤ ψ x := div_nonneg (bump_nonneg _) bump_mass.le

theorem pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < ψ x := div_pos (bump_pos hx) bump_mass

theorem outside {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : ψ x = 0 := by
  simp only [mem_Ioo,not_and_or,not_lt] at hx
  rcases hx with hx|hx
  · simp [ψ,bump,expNegInvGlue.zero_of_nonpos hx]
  · simp [ψ,bump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]

def P := primitive ψ

theorem P_zero : P 0 = 0 := by simp [P,primitive]

theorem P_one : P 1 = 1 := by
  simp only [P,primitive,ψ,intervalIntegral.integral_div,div_self bump_mass.ne']

theorem P_deriv (x : ℝ) : HasDerivAt P (ψ x) x :=
  intervalIntegral.integral_hasDerivAt_right (smooth.continuous.intervalIntegrable _ _)
    (smooth.continuous.stronglyMeasurableAtFilter _ _) smooth.continuous.continuousAt

theorem P_continuous : Continuous P :=
  continuous_iff_continuousAt.mpr fun x => (P_deriv x).continuousAt

theorem increment (x y : ℝ) : P y - P x = ∫ t in x..y, ψ t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => P_deriv t)
    (smooth.continuous.intervalIntegrable _ _)).symm

theorem P_strict : StrictMonoOn P (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  obtain ⟨z,hxz,hzy⟩ := exists_between h
  rw [← sub_pos,increment]
  exact intervalIntegral.integral_pos h smooth.continuous.continuousOn
    (fun _ _ => nonneg _) ⟨z,⟨hxz.le,hzy.le⟩,pos ⟨hx.1.trans_lt hxz,hzy.trans_le hy.2⟩⟩

def forward (t : I) : I :=
  ⟨P t, P_zero ▸ P_strict.monotoneOn (left_mem_Icc.mpr zero_le_one) t.property t.property.1,
    P_one ▸ P_strict.monotoneOn t.property (right_mem_Icc.mpr zero_le_one) t.property.2⟩

theorem bijective : Function.Bijective forward := by
  constructor
  · exact fun x y h => Subtype.ext (P_strict.injOn x.property y.property (congrArg Subtype.val h))
  · intro y
    have h : (y : ℝ) ∈ Icc (P 0) (P 1) := by rw [P_zero,P_one]; exact y.property
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one P_continuous.continuousOn h
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def chart : I ≃ₜ I :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective)
    ((P_continuous.comp continuous_subtype_val).subtype_mk _)


/-- The profile ψ after using distance along the moving wall as the
coordinate, extended continuously by zero. -/
def profile (y : ℝ) := ψ (chart.symm (projIcc 0 1 zero_le_one y))

theorem profile_continuous : Continuous profile :=
  smooth.continuous.comp (continuous_subtype_val.comp
    (chart.symm.continuous.comp continuous_projIcc))

theorem profile_nonneg (x : ℝ) : 0 ≤ profile x := nonneg _

theorem profile_eval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : profile (P t) = ψ t := by
  have h := (forward ⟨t,ht⟩).property
  change P t ∈ Icc (0:ℝ) 1 at h
  rw [profile,projIcc_of_mem _ h]
  change ψ (chart.symm (chart ⟨t,ht⟩)) = _
  rw [chart.symm_apply_apply]

theorem profile_left {x : ℝ} (hx : x ≤ 0) : profile x = 0 := by
  have h : profile 0 = 0 := by
    calc
      _ = ψ 0 := by simpa only [P_zero] using profile_eval (t := 0) (by norm_num)
      _ = 0 := outside (by norm_num)
  exact (show profile x = profile 0 by
      rw [profile,profile,projIcc_of_le_left _ hx,projIcc_of_le_left _ le_rfl]).trans h

theorem profile_right {x : ℝ} (hx : 1 ≤ x) : profile x = 0 := by
  have h : profile 1 = 0 := by
    calc
      _ = ψ 1 := by simpa only [P_one] using profile_eval (t := 1) (by norm_num)
      _ = 0 := outside (by norm_num)
  exact (show profile x = profile 1 by
    rw [profile,profile,projIcc_of_right_le _ hx,projIcc_of_right_le _ le_rfl]).trans h

def mass := ∫ x in (0:ℝ)..1, ψ x ^ 2

theorem mass_pos : 0 < mass :=
  intervalIntegral.integral_pos zero_lt_one (smooth.continuous.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨1/2,by norm_num,sq_pos_of_pos (pos (by norm_num))⟩

/-- Change of variables under the transition, including the Jacobian ψ. -/
theorem profile_mass : (∫ y in (0:ℝ)..1, profile y) = mass := by
  let G (t : ℝ) := primitive profile (P t)
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G (ψ t ^ 2) t := by
    intro t ht
    have h : HasDerivAt (primitive profile) (profile (P t)) (P t) :=
      intervalIntegral.integral_hasDerivAt_right (profile_continuous.intervalIntegrable _ _)
        (profile_continuous.stronglyMeasurableAtFilter _ _) profile_continuous.continuousAt
    simpa only [sq,profile_eval (Ioo_subset_Icc_self ht)] using! h.comp t (P_deriv t)
  have hc : Continuous G := (intervalIntegral.continuous_primitive
    profile_continuous.intervalIntegrable 0).comp P_continuous
  rw [mass,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    hd ((smooth.continuous.pow 2).intervalIntegrable 0 1)]
  simp [G,P_zero,P_one,primitive]

def W (r d x : ℝ) := profile ((-x)/(r*d)) / d

theorem W_continuous (r d : ℝ) : Continuous (W r d) :=
  (profile_continuous.comp (continuous_neg.div_const _)).div_const _

theorem W_wall {r d t : ℝ} (hr : 0 < r) (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1) :
    W r d (-(r*d)*P t) = ψ t / d := by
  have he : -(-(r*d)*P t)/(r*d) = P t := by field_simp
  rw [W,he,profile_eval ht]

theorem W_zero {r d x : ℝ} (hr : 0 < r) (hd : 0 < d) (hx : 0 ≤ x) :
    W r d x = 0 := by
  rw [W,profile_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (by positivity)),
    zero_div]

theorem W_bounded (r d : ℝ) : ∃ M : ℝ, ∀ x, |W r d x| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (smooth.continuous.div_const d).continuousOn
  exact ⟨M,fun x => by
    simpa only [W,profile,Real.norm_eq_abs] using
      hM _ (chart.symm (projIcc 0 1 zero_le_one ((-x)/(r*d)))).property⟩


theorem W_empty {r d x : ℝ} (hr : 0 < r) (hd : 0 < d) (hx : x ≤ -(r*d)) :
    W r d x = 0 := by
  have hx' : 1 ≤ -x/(r*d) := (le_div_iff₀ (by positivity : 0 < r*d)).mpr (by linarith)
  rw [W,profile_right hx',zero_div]

theorem W_mass {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (∫ x in -(r*d)..0, W r d x) = r * mass := by
  let G (x : ℝ) := -r * primitive profile (-x/(r*d))
  have hd' (x : ℝ) : HasDerivAt G (W r d x) x := by
    have h : HasDerivAt (primitive profile) (profile (-x/(r*d))) (-x/(r*d)) :=
      intervalIntegral.integral_hasDerivAt_right (profile_continuous.intervalIntegrable _ _)
        (profile_continuous.stronglyMeasurableAtFilter _ _) profile_continuous.continuousAt
    convert! (h.comp x ((hasDerivAt_id' x).neg.div_const (r*d))).const_mul (-r) using 1
    unfold W
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x)
    ((W_continuous r d).intervalIntegrable _ _)]
  simp [G,primitive,div_self (by positivity : r*d ≠ 0),profile_mass]

/-- After the first change the surviving value is W on the strip when
r is positive, and zero everywhere when r is nonpositive. -/
theorem first_limit {ι : Type*} {L : Filter ι} {f : ι → Change}
    {r d : ℝ} (hd : 0 < d)
    (hi : ∀ i, ∀ z : ℝ, 0 ≤ z → (f i).u 0 z = 0)
    (hw : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, (f i).wall t = -(r*d)*P t)
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, (f i).u t 0 = ψ t / d)
    (hl : Tendsto (fun i => (f i).width) L (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => (f i).final x) L (𝓝 (if 0 < r then W r d x else 0)) := by
  have he (i : ι) : (f i).wall 1 = -(r*d) := by
    rw [hw i 1 (by norm_num),P_one,mul_one]
  by_cases hx : -(r*d) < x
  · have hx' : ∀ᶠ i in L, (f i).wall 1 < x := Eventually.of_forall fun i => by rwa [he]
    split
    · rename_i hr
      obtain ⟨M,hM⟩ := W_bounded r d
      apply Change.creation (W_continuous r d).continuousAt hM _ _ hl hx'
      · refine Eventually.of_forall fun i z hz => ?_
        rw [hi i z hz,hw i 0 (by norm_num),P_zero,mul_zero,zero_add,
          W_zero hr hd (mul_nonneg (f i).pos.le hz)]
      · refine Eventually.of_forall fun i t ht => ?_
        rw [hu i t ht,hw i t ht,W_wall hr hd ht]
    · rename_i hr
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0:ℝ) 1) (smooth.continuous.div_const d).continuousOn
      have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
      apply Change.final_limit _ hl hx'
      refine ⟨M+1,by positivity,?_⟩
      intro ε hε
      refine ⟨x - -(r*d),sub_pos.mpr hx,Eventually.of_forall fun i => ?_⟩
      constructor
      · intro z hz
        rw [hi i z hz,sub_zero,abs_zero]
        exact ⟨by positivity,fun _ => hε.le⟩
      · intro t ht
        rw [hu i t ht,sub_zero]
        constructor
        · rw [← Real.norm_eq_abs]
          exact (hM _ ht).trans (le_add_of_nonneg_right zero_le_one)
        · intro hy
          have hle : P t ≤ 1 := (forward ⟨t,ht⟩).property.2
          have hrd : 0 ≤ -(r*d) :=
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hr) hd.le)
          rw [hw i t ht] at hy
          linarith [(abs_lt.mp hy).1,mul_le_of_le_one_right hrd hle]
  · have hz : (if 0 < r then W r d x else 0) = 0 := by
      split
      · exact W_empty (by assumption) hd (not_lt.mp hx)
      · rfl
    rw [hz]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun i => ?_
    change (0:ℝ) = (f i).final x
    exact (ite_eq_right (show ¬ (f i).wall 1 < x by rwa [he])).symm


end Transition
end SingleControl.Cone
