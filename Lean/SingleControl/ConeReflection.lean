module
public import SingleControl.ConeLimit

/-! # Reflected heat on a receding half-line before and between cuts -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- Relative density of the killed transition. The wall is at −b and
the free increment has standard deviation s. -/
def survive (b s z v : ℝ) : ℝ :=
  if 0 < z+b ∧ 0 < v+b then 1 - exp (-(2*(z+b)*(v+b)/s^2)) else 0

theorem survive_bounds (b s z v : ℝ) : survive b s z v ∈ Icc (0:ℝ) 1 := by
  unfold survive
  split
  · rename_i h
    exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.1.le) h.2.le)
          (sq_nonneg _)))),sub_le_self _ (exp_pos _).le⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- The image term is the normal density with source reflected across −b. -/
theorem reflected_density {b s z v : ℝ} (hs : 0 < s)
    (hz : 0 < z+b) (hv : 0 < v+b) :
    density ((v-z)/s) * survive b s z v =
      density ((v-z)/s) - density ((v-(-2*b-z))/s) := by
  rw [survive,ite_eq_left ⟨hz,hv⟩,mul_sub,mul_one]
  congr 1
  unfold density
  rw [div_mul_eq_mul_div,← exp_add]
  congr 2
  field_simp
  ring

theorem survive_limit {s : ℝ} (hs : 0 < s) {b z v : ℝ → ℝ} {x y : ℝ}
    (hb : Tendsto b atTop atTop) (hz : Tendsto z atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun D => survive (b D) s (z D) (v D)) atTop (𝓝 1) := by
  have h₁ := hz.add_atTop hb
  have h₂ := hv.add_atTop hb
  have ht := (((h₁.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_atTop₀ h₂).atTop_div_const (sq_pos_of_pos hs))
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [h₁.eventually (eventually_gt_atTop 0),
    h₂.eventually (eventually_gt_atTop 0)] with D h₁' h₂'
  exact (ite_eq_left ⟨h₁',h₂'⟩).symm

/-- Height of the wall below zero, normalized by the standard deviation
at the end of this interval. -/
def depth (D ρ r : ℝ) (n : ℕ) := r * D / ρ^n

theorem depth_limit {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (n : ℕ) :
    Tendsto (fun D => depth D ρ r n) atTop atTop :=
  (tendsto_id.const_mul_atTop hr).atTop_div_const (pow_pos hρ n)


theorem survive_measurable {X : Type*} [MeasurableSpace X] {z v : X → ℝ}
    (hz : Measurable z) (hv : Measurable v) (b s : ℝ) :
    Measurable (fun x => survive b s (z x) (v x)) := by
  unfold survive
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const (hz.add measurable_const)).inter
    (measurableSet_lt measurable_const (hv.add measurable_const))

/-- A Dirichlet heat step in standardized variables, with mean z,
standard deviation s and initial and terminal wall at −b in the same units. -/
def evolve (b s : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, density y * survive b s z (z+s*y) * f (z+s*y)

theorem evolve_measurable {f : ℝ → ℝ} (hf : Measurable f) (b s : ℝ) :
    Measurable (evolve b s f) := by
  unfold evolve
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hv : Measurable (fun p : ℝ × ℝ => p.1 + s * p.2) := by fun_prop
  exact (((density_continuous.measurable.comp measurable_snd).mul
    (survive_measurable measurable_fst hv b s)).mul (hf.comp hv)).stronglyMeasurable

theorem evolve_dom {f : ℝ → ℝ} {a s : ℝ} (hs : |s| ≤ 1)
    (hf : ∀ x, |f x| ≤ |x| + a) (b z y : ℝ) :
    ‖density y * survive b s z (z+s*y) * f (z+s*y)‖ ≤ density y * (|y| + (|z|+a)) := by
  obtain ⟨hn,hu⟩ := survive_bounds b s z (z+s*y)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (density_pos _),abs_of_nonneg hn]
  have hxy := abs_add_le z (s*y)
  rw [abs_mul] at hxy
  exact mul_le_mul (mul_le_of_le_one_right (density_pos y).le hu)
    ((hf _).trans (by linarith [mul_le_of_le_one_left (abs_nonneg y) hs]))
    (abs_nonneg _) (density_pos y).le

theorem evolve_bound {f : ℝ → ℝ} {a s : ℝ} (hs : |s| ≤ 1)
    (hf : ∀ x, |f x| ≤ |x| + a) (b z : ℝ) :
    |evolve b s f z| ≤ mass₁ + (|z|+a) := by
  rw [← envelope_mass,← Real.norm_eq_abs,evolve]
  exact norm_integral_le_of_norm_le (envelope _)
    (Eventually.of_forall (evolve_dom hs hf b z))


/-- Convergence stable under displacement of the evaluation point.
A single cut threshold may be exceptional. -/
def Away (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, ∀ x : ℝ, x ≠ a → ∀ z : ℝ → ℝ, Tendsto z atTop (𝓝 x) →
    Tendsto (fun D => g D (z D)) atTop (𝓝 (f x))

theorem evolve_limit {s : ℝ} (hs : 0 < s) (h₁ : s ≤ 1)
    {b z : ℝ → ℝ} {x : ℝ} (hb : Tendsto b atTop atTop) (hz : Tendsto z atTop (𝓝 x))
    {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hm : ∀ D, Measurable (g D))
    {a : ℝ} (hd : ∀ D v, |g D v| ≤ |v| + a) (ht : Away g f) :
    Tendsto (fun D => evolve (b D) s (g D) (z D)) atTop
      (𝓝 (∫ y, density y * f (x+s*y))) := by
  unfold evolve
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => density y * (|y| + (|x| + 1 + a))) ?_ ?_ (envelope _) ?_
  · refine Eventually.of_forall fun D => ?_
    have hv : Measurable (fun y => z D + s*y) := by fun_prop
    exact ((density_continuous.measurable.mul
      (survive_measurable measurable_const hv (b D) s)).mul
        ((hm D).comp hv)).aestronglyMeasurable
  · filter_upwards [hz.abs.eventually_lt_const (lt_add_one |x|)] with D hD
    refine Eventually.of_forall fun y => ?_
    refine (evolve_dom (by rwa [abs_of_pos hs]) (hd D) _ _ y).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (density_pos y).le
  · obtain ⟨t,ht⟩ := ht
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ (t - x)/s := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hxy : x+s*y ≠ t := fun h => hy ((eq_div_iff hs.ne').mpr (by linarith))
    have hv := hz.add (tendsto_const_nhds (x := s*y))
    have hp := survive_limit hs hb hz hv
    simpa only [mul_one] using (((tendsto_const_nhds (x := density y)).mul hp).mul
      (ht _ hxy _ hv))


/-- With a distant wall we use reflected kernels between successive
instantaneous cuts. The last value is the positive part at time 1/2. -/
def reflected (D ρ r : ℝ) : List ℝ → ℝ → ℝ
  | [], x => max x 0
  | e::es, x =>
    if -(e*r) < x then evolve (depth D ρ r es.length) (√(1-ρ^2))
      (reflected D ρ r es) (ρ*x) else 0

theorem reflected_measurable (D ρ r : ℝ) (es : List ℝ) :
    Measurable (reflected D ρ r es) := by
  induction es with
  | nil => exact measurable_id.max measurable_const
  | cons e es ih =>
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((evolve_measurable ih _ _).comp (measurable_const.mul measurable_id)) measurable_const

theorem reflected_bound {ρ : ℝ} (hρ : |ρ| ≤ 1) (D r : ℝ) (es : List ℝ) (x : ℝ) :
    |reflected D ρ r es x| ≤ |x| + es.length * mass₁ := by
  induction es generalizing x with
  | nil =>
    rw [reflected,abs_of_nonneg (le_max_right _ _)]
    simpa using max_le (le_abs_self x) (abs_nonneg x)
  | cons e es ih =>
    rw [reflected,List.length_cons,Nat.cast_add,Nat.cast_one]
    split
    · have hs : |√(1-ρ^2)| ≤ 1 := by
        rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_one]
        exact sub_le_self _ (sq_nonneg _)
      refine (evolve_bound hs ih _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg x) hρ]
    · rw [abs_zero]
      exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) mass₁_nonneg)

theorem reflected_limit {ρ r : ℝ} (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : 0 < r)
    (es : List ℝ) :
    Away (fun D => reflected D ρ r es) (value ρ r es) := by
  induction es with
  | nil => exact ⟨0,fun _ _ _ hz => hz.max tendsto_const_nhds⟩
  | cons e es ih =>
    refine ⟨-(e*r),?_⟩
    intro x hx z hz
    simp only [reflected,value]
    rcases lt_or_gt_of_ne hx with h|h
    · rw [ite_eq_right h.not_gt]
      apply tendsto_const_nhds.congr'
      filter_upwards [hz.eventually_lt_const h] with D hD
      exact (ite_eq_right hD.not_gt).symm
    rw [ite_eq_left h]
    have hs : 0 < √(1-ρ^2) := sqrt_pos.mpr (by nlinarith)
    have hsu : √(1-ρ^2) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    have ht := evolve_limit hs hsu (depth_limit hρ hr es.length)
      ((tendsto_const_nhds (x := ρ)).mul hz) (fun D => reflected_measurable D ρ r es)
      (fun D => reflected_bound (by rw [abs_of_pos hρ]; exact h₁.le) D r es) ih
    apply ht.congr'
    filter_upwards [hz.eventually_const_lt h] with D hD
    exact (ite_eq_left hD).symm

end SingleControl.Cone
