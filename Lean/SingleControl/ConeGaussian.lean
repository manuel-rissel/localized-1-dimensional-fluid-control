module
public import SingleControl.ConeBoundary
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The standard normal chart for the cut construction -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- Standard normal density. -/
def density (x : ℝ) := exp (-(1/2) * x^2) / √(π / (1/2))

theorem density_pos (x : ℝ) : 0 < density x := by
  unfold density
  positivity

theorem density_integrable : Integrable density := by
  exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).div_const _

theorem density_mass : ∫ x, density x = 1 := by
  unfold density
  rw [integral_div,integral_gaussian,div_self (by positivity)]

/-- The standard normal distribution function, with values in [0,1]. -/
def normal (r : ℝ) : I :=
  ⟨∫ x in Iic r, density x,
    integral_nonneg (fun x => (density_pos x).le),
    (setIntegral_le_integral density_integrable
      (Eventually.of_forall fun x => (density_pos x).le)).trans_eq density_mass⟩

theorem normal_sub (a b : ℝ) :
    (normal b : ℝ) - normal a = ∫ x in a..b, density x :=
  intervalIntegral.integral_Iic_sub_Iic
    density_integrable.integrableOn density_integrable.integrableOn

theorem normal_continuous : Continuous normal := by
  apply continuous_induced_rng.mpr
  change Continuous fun r => (normal r : ℝ)
  have h : (fun r => (normal r : ℝ)) =
      fun r => (∫ x in (0:ℝ)..r, density x) + normal 0 := by
    funext r
    rw [← normal_sub,sub_add_cancel]
  rw [h]
  exact (intervalIntegral.continuous_primitive
    (fun _ _ => density_integrable.intervalIntegrable) 0).add continuous_const

theorem normal_strictMono : StrictMono normal := by
  intro a b hab
  change (normal a : ℝ) < normal b
  rw [← sub_pos,normal_sub]
  apply intervalIntegral.integral_pos hab
  · have hc : Continuous density := by unfold density; fun_prop
    exact hc.continuousOn
  · exact fun x _ => (density_pos x).le
  · exact ⟨a,⟨le_rfl,hab.le⟩,density_pos a⟩

theorem normal_reflect (r : ℝ) : (normal (-r) : ℝ) = 1 - normal r := by
  change (∫ x in Iic (-r), density x) = 1 - ∫ x in Iic r, density x
  rw [← integral_comp_neg_Ioi,eq_sub_iff_add_eq,add_comm]
  have he : (fun x => density (-x)) = density := by funext x; simp [density]
  rw [he,intervalIntegral.integral_Iic_add_Ioi
    density_integrable.integrableOn density_integrable.integrableOn,density_mass]


theorem density_continuous : Continuous density := by unfold density; fun_prop

theorem integral_right (r : ℝ) : (∫ x in Ioi (-r), density x) = (normal r : ℝ) := by
  rw [← integral_comp_neg_Iic]
  have he : (fun x => density (-x)) = density := by funext x; simp [density]
  rw [he]
  rfl

/-- The absolute first moment used for all dominating functions. -/
def mass₁ := ∫ y, density y * |y|

theorem mass₁_nonneg : 0 ≤ mass₁ :=
  integral_nonneg fun y => mul_nonneg (density_pos y).le (abs_nonneg _)

theorem density_abs : Integrable (fun y => density y * |y|) := by
  have h := ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).div_const
    (√(π / (1/2)))).abs
  convert h using 1
  ext y
  rw [mul_div_assoc,abs_mul,show exp (-(1/2) * y ^ 2) / √(π / (1/2)) = density y from rfl,
    abs_of_pos (density_pos y),mul_comm]

theorem envelope (a : ℝ) : Integrable (fun y => density y * (|y| + a)) := by
  simp only [mul_add]
  exact density_abs.add (density_integrable.mul_const a)

theorem envelope_mass (a : ℝ) : (∫ y, density y * (|y| + a)) = mass₁ + a := by
  simp only [mul_add]
  rw [integral_add density_abs (density_integrable.mul_const a),integral_mul_const,
    density_mass,one_mul]
  rfl

/-- The strictly positive factor divided out at the end of the cuts. -/
def gain := ∫ y, density y * max y 0

theorem gain_pos : 0 < gain := by
  have hc : Continuous (fun y => density y * max y 0) := density_continuous.mul (continuous_id.max (continuous_const (y := (0:ℝ))))
  have hi : Integrable (fun y => density y * max y 0) := by
    apply density_abs.mono' hc.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_pos y).le (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (density_pos y).le
  exact integral_pos_of_integrable_nonneg_nonzero (x := (1:ℝ)) hc hi
    (fun y => mul_nonneg (density_pos y).le (le_max_right _ _))
    (mul_pos (density_pos 1) (lt_max_of_lt_left zero_lt_one)).ne'

/-- One step in standardized coordinates, for consecutive observation
times in ratio ρ². The final unscaled endpoint has variance one. -/
def step (ρ x y : ℝ) := ρ*x + √(1 - ρ^2)*y

theorem step_zero (x y : ℝ) : step 0 x y = y := by simp [step]

theorem step_bound {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) : |step ρ x y| ≤ |x| + |y| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hρ)
    (mul_le_of_le_one_left (abs_nonneg _) (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))))


/-- Backwards integral of the remaining cuts, conditional on the present
standardized position. Each transition uses a fresh standard normal. -/
def value (ρ r : ℝ) : List ℝ → ℝ → ℝ
  | [], x => max x 0
  | e::es, x =>
    if -(e*r) < x then ∫ y, density y * value ρ r es (step ρ x y) else 0

/-- Gaussian convolution for the whole list, including the first sample. -/
def payoff (ρ r : ℝ) (es : List ℝ) := ∫ x, density x * value ρ r es x

theorem value_measurable (ρ : ℝ) (es : List ℝ) :
    Measurable (fun z : ℝ × ℝ => value ρ z.1 es z.2) := by
  induction es with
  | nil =>
    simp only [value]
    fun_prop
  | cons e es ih =>
    simp only [value]
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact (density_continuous.measurable.comp measurable_snd).mul
      (ih.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.1,step ρ z.1.2 z.2))
        by unfold step; fun_prop))

theorem payoff_measurable (ρ : ℝ) (es : List ℝ) : Measurable fun r => payoff ρ r es := by
  unfold payoff
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((density_continuous.measurable.comp measurable_snd).mul
    (value_measurable ρ es)).stronglyMeasurable

theorem value_nonneg (ρ r : ℝ) (es : List ℝ) (x : ℝ) : 0 ≤ value ρ r es x := by
  induction es generalizing x with
  | nil => exact le_max_right _ _
  | cons e es ih =>
    rw [value]
    split
    · exact integral_nonneg (fun y => mul_nonneg (density_pos _).le (ih _))
    · exact le_rfl

theorem value_bound {ρ : ℝ} (hρ : |ρ| ≤ 1) (r : ℝ) (es : List ℝ) (x : ℝ) :
    value ρ r es x ≤ |x| + es.length * mass₁ := by
  induction es generalizing x with
  | nil => simpa [value] using max_le (le_abs_self x) (abs_nonneg x)
  | cons e es ih =>
    rw [value,List.length_cons,Nat.cast_add,Nat.cast_one]
    split
    · have h : (∫ y, density y * value ρ r es (step ρ x y)) ≤
          ∫ y, density y * (|y| + (|x| + es.length * mass₁)) := by
        apply integral_mono_of_nonneg
          (Eventually.of_forall (fun y => mul_nonneg (density_pos y).le (value_nonneg ..)))
          (envelope _)
        refine Eventually.of_forall fun y => mul_le_mul_of_nonneg_left ?_ (density_pos y).le
        linarith [ih (step ρ x y),step_bound hρ x y]
      rw [envelope_mass] at h
      linarith
    · exact add_nonneg (abs_nonneg x) (mul_nonneg (by positivity) mass₁_nonneg)

theorem payoff_bound {ρ : ℝ} (hρ : |ρ| ≤ 1) (r : ℝ) (es : List ℝ) :
    |payoff ρ r es| ≤ mass₁ + es.length * mass₁ := by
  have hn : ∀ x, 0 ≤ density x * value ρ r es x :=
    fun x => mul_nonneg (density_pos x).le (value_nonneg ..)
  rw [payoff,abs_of_nonneg (integral_nonneg hn),← envelope_mass]
  apply integral_mono_of_nonneg (Eventually.of_forall hn) (envelope _)
  exact Eventually.of_forall fun x =>
    mul_le_mul_of_nonneg_left (value_bound hρ r es x) (density_pos x).le


/-- Each cut discards a single exceptional position. The induction
allows the incoming standardized position to vary with the time ratio. -/
theorem value_limit (r : ℝ) (es : List ℝ) :
    ∀ᵐ x ∂volume, ∀ u : ℝ → ℝ, Tendsto u (𝓝 0) (𝓝 x) →
      Tendsto (fun ρ => value ρ r es (u ρ)) (𝓝 0) (𝓝 (value 0 r es x)) := by
  induction es with
  | nil => exact Eventually.of_forall fun x u h => h.max tendsto_const_nhds
  | cons e es ih =>
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -(e*r) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    intro u hu
    simp only [value]
    rcases lt_or_gt_of_ne hx with h|h
    · rw [ite_eq_right h.not_gt]
      apply tendsto_const_nhds.congr'
      filter_upwards [hu.eventually (gt_mem_nhds h)] with ρ hρ
      exact (ite_eq_right (not_lt.mpr (le_of_lt hρ))).symm
    rw [ite_eq_left h]
    have hlim : Tendsto (fun ρ => ∫ y, density y * value ρ r es (step ρ (u ρ) y))
        (𝓝 0) (𝓝 (∫ y, density y * value 0 r es (step 0 x y))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => density y * (|y| + (|x| + 1 + es.length * mass₁))) ?_ ?_ (envelope _) ?_
      · exact Eventually.of_forall fun ρ =>
          (density_continuous.measurable.mul ((value_measurable ρ es).comp
            (show Measurable (fun y => (r,step ρ (u ρ) y)) by unfold step; fun_prop))).aestronglyMeasurable
      · have hρ : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| < 1 :=
          tendsto_id.abs.eventually (gt_mem_nhds (by simp))
        filter_upwards [hρ,hu.abs.eventually (gt_mem_nhds (lt_add_one |x|))] with ρ hρ hb
        refine Eventually.of_forall fun y => ?_
        change |u ρ| < |x| + 1 at hb
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_pos y).le (value_nonneg ..))]
        apply mul_le_mul_of_nonneg_left _ (density_pos y).le
        linarith [value_bound hρ.le r es (step ρ (u ρ) y),step_bound hρ.le (u ρ) y]
      · filter_upwards [ih] with y hy
        rw [step_zero]
        apply tendsto_const_nhds.mul
        apply hy
        have ht : Tendsto (fun ρ => step ρ (u ρ) y) (𝓝 0) (𝓝 (step 0 x y)) := by
          unfold step
          exact (tendsto_id.mul hu).add
            ((tendsto_const_nhds.sub (tendsto_id.pow 2)).sqrt.mul tendsto_const_nhds)
        rwa [step_zero] at ht
    apply hlim.congr'
    filter_upwards [hu.eventually (lt_mem_nhds h)] with ρ hρ
    exact (ite_eq_left hρ).symm


/-- The finite Gaussian convolution tends to its value for independent
standard samples, including the positive part at the final time. -/
theorem payoff_limit (r : ℝ) (es : List ℝ) :
    Tendsto (fun ρ => payoff ρ r es) (𝓝 0) (𝓝 (payoff 0 r es)) := by
  unfold payoff
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => density y * (|y| + es.length * mass₁)) ?_ ?_ (envelope _) ?_
  · exact Eventually.of_forall fun ρ =>
      (density_continuous.measurable.mul ((value_measurable ρ es).comp
        (show Measurable (fun y => (r,y)) by fun_prop))).aestronglyMeasurable
  · have hρ : ∀ᶠ ρ : ℝ in 𝓝 0, |ρ| < 1 :=
      tendsto_id.abs.eventually (gt_mem_nhds (by simp))
    filter_upwards [hρ] with ρ hρ
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_pos y).le (value_nonneg ..))]
    exact mul_le_mul_of_nonneg_left (value_bound hρ.le r es y) (density_pos y).le
  · filter_upwards [value_limit r es] with y hy
    exact tendsto_const_nhds.mul (hy _ tendsto_const_nhds)

theorem payoff_cons (r e : ℝ) (es : List ℝ) :
    payoff 0 r (e::es) = (normal (e*r) : ℝ) * payoff 0 r es := by
  have he : (fun x => density x * value 0 r (e::es) x) =
      (Ioi (-(e*r))).indicator (fun x => density x * payoff 0 r es) := by
    funext x
    simp only [value,step_zero,indicator,mem_Ioi,payoff,mul_ite,mul_zero]
  change (∫ x, density x * value 0 r (e::es) x) = _
  rw [he,integral_indicator measurableSet_Ioi,integral_mul_const,integral_right]

theorem payoff_repeat (r e : ℝ) (es : List ℝ) (n : ℕ) :
    payoff 0 r (List.replicate n e ++ es) = (normal (e*r) : ℝ)^n * payoff 0 r es := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,payoff_cons,ih,pow_succ']
    ring

def cuts (n k : ℕ) : List ℝ :=
  List.replicate k 1 ++ List.replicate (n-k) (-1)

theorem payoff_independent (r : ℝ) (n k : ℕ) :
    payoff 0 r (cuts n k) = (normal r : ℝ)^k * (1 - (normal r : ℝ))^(n-k) * gain := by
  have h := payoff_repeat r (-1) [] (n-k)
  rw [List.append_nil,neg_one_mul,normal_reflect] at h
  rw [cuts,payoff_repeat,one_mul,h,← mul_assoc]
  rfl

end SingleControl.Cone
