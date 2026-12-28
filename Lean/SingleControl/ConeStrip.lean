module
public import SingleControl.ConeReflection

/-! # Starting from a thin strip and sending the remote wall to infinity -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


/-- The initial strip has width r/D. At the first sample, divide its
position by the standard deviation ρⁿ. p is a coordinate in [0,1]. -/
def shift (D ρ r : ℝ) (n : ℕ) (p : I) : ℝ := -(r * p.val / ρ^n) / D

/-- First reflected step, followed by all cuts and intervening steps. -/
def start (D ρ r : ℝ) (es : List ℝ) (p : I) :=
  evolve (depth D ρ r es.length) 1 (reflected D ρ r es) (shift D ρ r es.length p)

/-- The measure τ gives the distribution of the normalized strip after
dividing out its total mass. -/
def strip (τ : Measure I) (D ρ r : ℝ) (es : List ℝ) := ∫ p, start D ρ r es p ∂τ

variable {D ρ r R : ℝ} {τ : Measure I}

theorem shift_limit (ρ r : ℝ) (n : ℕ) (p : I) :
    Tendsto (fun D => shift D ρ r n p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem shift_bound (hD : 1 ≤ D) (hρ : 0 < ρ) (hr : |r| ≤ R) (n : ℕ) (p : I) :
    |shift D ρ r n p| ≤ R / ρ^n := by
  have hD' := zero_lt_one.trans_le hD
  rw [shift,abs_div,abs_neg,abs_div,abs_mul,abs_of_nonneg p.property.1,
    abs_of_pos (pow_pos hρ n),abs_of_pos hD']
  exact (div_le_self (div_nonneg (mul_nonneg (abs_nonneg r) p.property.1) (pow_pos hρ n).le) hD).trans
    (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg r) p.property.2).trans hr)
      (pow_pos hρ n).le)

theorem start_measurable (D ρ r : ℝ) (es : List ℝ) :
    Measurable (start D ρ r es) :=
  (evolve_measurable (reflected_measurable D ρ r es) _ _).comp
    (show Measurable (shift D ρ r es.length) by unfold shift; fun_prop)

theorem start_bound (hD : 1 ≤ D) (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : |r| ≤ R)
    (es : List ℝ) (p : I) :
    |start D ρ r es p| ≤ mass₁ + (R / ρ^es.length + es.length * mass₁) := by
  have hu : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact h₁.le
  exact (evolve_bound (by norm_num : |(1:ℝ)| ≤ 1) (reflected_bound hu D r es)
    _ _).trans (by linarith [shift_bound hD hρ hr es.length p])

theorem start_limit (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : 0 < r)
    (es : List ℝ) (p : I) :
    Tendsto (fun D => start D ρ r es p) atTop (𝓝 (payoff ρ r es)) := by
  have hu : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact h₁.le
  simpa only [start,payoff,one_mul,zero_add] using evolve_limit zero_lt_one le_rfl
    (depth_limit hρ hr es.length) (shift_limit ρ r es.length p)
    (fun D => reflected_measurable D ρ r es) (fun D => reflected_bound hu D r es)
    (reflected_limit hρ h₁ hr es)


variable [IsProbabilityMeasure τ]

theorem strip_bound (hD : 1 ≤ D) (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : |r| ≤ R)
    (es : List ℝ) :
    |strip τ D ρ r es| ≤ mass₁ + (R / ρ^es.length + es.length * mass₁) := by
  rw [← Real.norm_eq_abs,strip]
  have h := norm_integral_le_of_norm_le (μ := τ)
    (integrable_const (mass₁ + (R / ρ^es.length + es.length * mass₁)))
    (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact start_bound hD hρ h₁ hr es p) :
      ∀ᵐ p ∂τ, ‖start D ρ r es p‖ ≤ mass₁ + (R / ρ^es.length + es.length * mass₁))
  simpa using h

/-- With strip width r/D and wall at −rD the two limits can be taken
simultaneously. No regularity of the strip law is needed. -/
theorem strip_limit (τ : Measure I) [IsProbabilityMeasure τ]
    (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : 0 < r) (es : List ℝ) :
    Tendsto (fun D => strip τ D ρ r es) atTop (𝓝 (payoff ρ r es)) := by
  have he : payoff ρ r es = ∫ _ : I, payoff ρ r es ∂τ := by simp
  rw [he]
  unfold strip
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => mass₁ + (|r| / ρ^es.length + es.length * mass₁))
    (Eventually.of_forall fun D => (start_measurable D ρ r es).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall (start_limit hρ h₁ hr es))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact start_bound hD hρ h₁ le_rfl es p

theorem strip_scaled_limit (τ : Measure I) [IsProbabilityMeasure τ]
    (hρ : 0 < ρ) (h₁ : ρ < 1) (r : ℝ) (es : List ℝ) :
    Tendsto (fun D => -(max r 0) * strip τ D ρ r es) atTop
      (𝓝 (-(max r 0) * payoff ρ r es)) := by
  by_cases hr : 0 < r
  · exact tendsto_const_nhds.mul (strip_limit τ hρ h₁ hr es)
  · simp [max_eq_right (not_lt.mp hr)]


theorem survive_jointly {X : Type*} [MeasurableSpace X] {b z v : X → ℝ}
    (hb : Measurable b) (hz : Measurable z) (hv : Measurable v) (s : ℝ) :
    Measurable (fun x => survive (b x) s (z x) (v x)) := by
  unfold survive
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const (hz.add hb)).inter
    (measurableSet_lt measurable_const (hv.add hb))

theorem reflected_jointly (D ρ : ℝ) (es : List ℝ) :
    Measurable (fun p : ℝ × ℝ => reflected D ρ p.1 es p.2) := by
  induction es with
  | nil => simp only [reflected]; fun_prop
  | cons e es ih =>
    simp only [reflected,evolve]
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    let v := fun p : (ℝ × ℝ) × ℝ => ρ * p.1.2 + √(1-ρ^2)*p.2
    have hv : Measurable v := by unfold v; fun_prop
    refine Measurable.mul (Measurable.mul
      (density_continuous.measurable.comp measurable_snd) ?_)
      (ih.comp (show Measurable (fun p => (p.1.1,v p)) by fun_prop))
    unfold depth
    apply survive_jointly <;> fun_prop

theorem start_jointly (D ρ : ℝ) (es : List ℝ) :
    Measurable (fun p : ℝ × I => start D ρ p.1 es p.2) := by
  unfold start evolve
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  refine Measurable.mul (Measurable.mul
    (density_continuous.measurable.comp measurable_snd) ?_)
    ((reflected_jointly D ρ es).comp (show Measurable (fun p : (ℝ × I) × ℝ =>
      (p.1.1,shift D ρ p.1.1 es.length p.1.2 + 1 * p.2)) by unfold shift; fun_prop))
  unfold depth shift
  apply survive_jointly <;> fun_prop

theorem strip_measurable (τ : Measure I) [IsProbabilityMeasure τ] (D ρ : ℝ)
    (es : List ℝ) : Measurable (fun r => strip τ D ρ r es) :=
  ((start_jointly D ρ es).stronglyMeasurable.integral_prod_right).measurable


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q w : α → ℝ}

/-- The narrow-strip directions
for fixed finite wall depths and fixed positive time ratios. The law τ is
the normalized distribution of mass on the initial strip. -/
def StripCuts (τ : Measure I) (μ : Measure α) (q w : α → ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ D in atTop,
    Trace (boundary μ q w) q w (fun r => -(max r 0) * strip τ D ρ r (cuts n k))

theorem StripCuts.geometric (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (h : StripCuts τ μ q w) :
    GeometricCuts μ q w := by
  have : IsFiniteMeasure (weighted μ q w) := finite_weighted q hw₂
  intro n k hk
  have hu : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [h n k hk,self_mem_nhdsWithin,hu] with ρ h hρ h₁
  change 0 < ρ at hρ
  let es := cuts n k
  let f := fun D r : ℝ => -(max r 0) * strip τ D ρ r es
  let B := R * (mass₁ + (R / ρ^es.length + es.length * mass₁))
  let C := (boundary μ q w).preimage (pull μ hw hq).toContinuousLinearMap
  have hf : ∀ᶠ D in atTop, Contains C (f D) := by
    filter_upwards [h] with D hd
    exact (trace_iff hw hq ((measurable_id.max measurable_const).neg.mul
      (strip_measurable τ D ρ es))).mp hd
  have hu : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact h₁.le
  have hm : Measurable (fun r => -(max r 0) * payoff ρ r es) :=
    (measurable_id.max measurable_const).neg.mul (payoff_measurable ρ es)
  apply (trace_iff hw hq hm).mpr
  refine Contains.bounded hm hf (Eventually.of_forall fun r =>
    strip_scaled_limit τ hρ h₁ r es) (B := B) ?_ ?_
  · filter_upwards [weighted_bound hw hq hb] with r hr
    rw [abs_mul,abs_neg,abs_of_nonneg (le_max_right _ _)]
    refine mul_le_mul (max_le ((le_abs_self r).trans hr) hR)
      ((payoff_bound hu r es).trans ?_) (abs_nonneg _) hR
    exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
    filter_upwards [weighted_bound hw hq hb] with r hr
    dsimp [f]
    rw [abs_mul,abs_neg,abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((le_abs_self r).trans hr) hR)
      (strip_bound hD hρ h₁ hr es) (abs_nonneg _) hR


/-- Theorem A.8 after the short-time changes and restriction to the
successive half-lines. -/
theorem ray_of_strips (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    (hp : StripCuts τ μ q w) (hn : StripCuts τ μ (-q) w)
    {s : ℝ} (hs : |s| = 1) (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hsupp : tsupport F ⊆ Ioi 0) :
    Trace (boundary μ q w) q w (fun r => -s * F (s*r)) :=
  ray_of_geometric hw hw₂ hq hR hb (hp.geometric hw hw₂ hq hR hb)
    (hn.geometric hw hw₂ hq.neg hR (by simpa using hb)) hs F hc hf hsupp

/-- Corollary A.9 with the same short-time input. -/
theorem exact_of_strips (hw : Measurable w) (hw₂ : MemLp w 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R)
    (hp : StripCuts τ μ q w) (hn : StripCuts τ μ (-q) w) :
    (boundary μ q w).carrier =
      (pull μ hw hq) '' {H : Space (weighted μ q w) |
        ∀ᵐ r ∂weighted μ q w, r * H r ≤ 0 ∧ (r = 0 → H r = 0)} :=
  exact_of_geometric hw hw₂ hq hR hb (hp.geometric hw hw₂ hq hR hb)
    (hn.geometric hw hw₂ hq.neg hR (by simpa using hb))

end SingleControl.Cone
