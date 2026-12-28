module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the integral of speed by increments of a variation function -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.CellVariation
open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u v : ℝ → E} {a b x y δ ε : ℝ}

private theorem speed_local (hv : Continuous v) (hu : ∀ t, HasDerivAt u (v t) t)
    (hxy : x ≤ y) (he : ∀ t ∈ Icc x y, ‖v t - v x‖ ≤ ε) :
    (∫ t in x..y, ‖v t‖) ≤ ‖u y - u x‖ + 2*ε*(y-x) := by
  have h₁ : (∫ t in x..y, ‖v t‖) ≤ (y-x) * (ε + ‖v x‖) := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hxy (hv.norm.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro t ht
    linarith [norm_sub_norm_le (v t) (v x),he t ht]
  have h₂ : ‖(y-x) • v x - (u y-u x)‖ ≤ ε * (y-x) := by
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hu t) (hv.intervalIntegrable x y)
    rw [← hd,← intervalIntegral.integral_const,← intervalIntegral.integral_sub
      intervalIntegrable_const (hv.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (congrArg (ε * ·) (abs_of_nonneg (sub_nonneg.mpr hxy)))
    intro t ht
    rw [uIoc_of_le hxy] at ht
    rw [norm_sub_rev]
    exact he t (Ioc_subset_Icc_self ht)
  have h₃ := norm_sub_norm_le ((y-x) • v x) (u y-u x)
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hxy)] at h₃
  linarith

private theorem subdivide {p : ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hδ : 0 < δ)
    (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x < δ →
      (∫ t in x..y, f t) ≤ p y-p x + ε*(y-x)) :
    (∫ t in a..b, f t) ≤ p b-p a + ε*(b-a) := by
  have hn : ∀ n : ℕ, ∀ y ∈ Icc a b, y-a ≤ n*(δ/2) →
      (∫ t in a..y, f t) ≤ p y-p a + ε*(y-a) := by
    intro n
    induction n with
    | zero =>
      intro y hy hl
      exact h _ _ le_rfl hy.1 hy.2 (hl.trans_lt (by simpa using hδ))
    | succ n ih =>
      intro y hy hl
      rcases lt_or_ge (y-a) δ with hy'|hy'
      · exact h _ _ le_rfl hy.1 hy.2 hy'
      let x := y - δ/2
      have hx : a ≤ x := by dsimp [x]; linarith
      have hxy : x ≤ y := sub_le_self _ (half_pos hδ).le
      have hnx : x-a ≤ n*(δ/2) := by
        rw [Nat.cast_succ,add_mul,one_mul] at hl
        dsimp [x]
        linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a x) (hf.intervalIntegrable x y)]
      have ht := h x y hx hxy hy.2 (by dsimp [x]; linarith)
      linarith [ih x ⟨hx,hxy.trans hy.2⟩ hnx]
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b-a)/(δ/2))
  exact hn n b (right_mem_Icc.mpr hab) ((div_lt_iff₀ (half_pos hδ)).mp hn').le

/-- A variation envelope may be rough. Only the curve being bounded
needs a continuous derivative. -/
theorem integral {p : ℝ → ℝ} (hv : Continuous v) (hu : ∀ t, HasDerivAt u (v t) t)
    (hab : a ≤ b)
    (hp : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ‖u y-u x‖ ≤ p y-p x) :
    (∫ t in Icc a b, ‖v t‖) ≤ p b-p a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  have hl : Tendsto (fun ε : ℝ => p b-p a + 2*ε*(b-a)) (𝓝[>] 0) (𝓝 (p b-p a)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa using (tendsto_const_nhds (x := p b-p a)).add ((h0.const_mul 2).mul_const (b-a))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hv.continuousOn (s := Icc a b))) ε (show 0 < ε from hε)
  refine subdivide hv.norm hδ hab ?_
  intro x y hx hxy hy hs
  refine (speed_local hv hu hxy ?_).trans (add_le_add (hp x y hx hxy hy) le_rfl)
  intro t ht
  rw [← dist_eq_norm]
  refine le_of_lt (h t ⟨hx.trans ht.1,ht.2.trans hy⟩ x ⟨hx,hxy.trans hy⟩ ?_)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact by linarith [ht.2]

variable {X : Type*} [MetricSpace X] {z : ℝ → X} {K : ℝ}

/-- Variation of the input controls the integral of the speed of any
smooth output satisfying a uniform Lipschitz bound on increments. -/
theorem of_bv (hv : Continuous v) (hu : ∀ t, HasDerivAt u (v t) t)
    (hab : a ≤ b) (hK : 0 ≤ K) (hz : BoundedVariationOn z (Icc a b))
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ‖u y-u x‖ ≤ K * dist (z y) (z x)) :
    (∫ t in Icc a b, ‖v t‖) ≤ K * (eVariationOn z (Icc a b)).toReal := by
  let p t := K * (eVariationOn z (Icc a b ∩ Icc a t)).toReal
  have hn : ∀ x y, eVariationOn z (Icc a b ∩ Icc x y) ≠ ⊤ :=
    fun _ _ => (lt_of_le_of_lt (eVariationOn.mono _ inter_subset_left) hz.lt_top).ne
  refine (integral (p := p) hv hu hab ?_).trans ?_
  · intro x y hx hxy hy
    have he := congrArg ENNReal.toReal (eVariationOn.Icc_add_Icc z hx hxy
      (show x ∈ Icc a b from ⟨hx,hxy.trans hy⟩))
    rw [ENNReal.toReal_add (hn _ _) (hn _ _)] at he
    have hd := ENNReal.toReal_mono (hn x y) (eVariationOn.edist_le z
      (show y ∈ Icc a b ∩ Icc x y from ⟨⟨hx.trans hxy,hy⟩,hxy,le_rfl⟩)
      ⟨⟨hx,hxy.trans hy⟩,le_rfl,hxy⟩)
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hd
    unfold p
    rw [← he,mul_add,add_sub_cancel_left]
    exact (h x y hx hxy hy).trans (mul_le_mul_of_nonneg_left hd hK)
  · refine (sub_le_self _ (show 0 ≤ p a from mul_nonneg hK ENNReal.toReal_nonneg)).trans_eq ?_
    simp [p]

end SingleControl.ImpulseGeneral.CellVariation
