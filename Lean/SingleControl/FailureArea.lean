module
public import SingleControl.Spin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Failure area of the half-turn -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton.Box
open Real LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable (B : Box)

theorem small {x : Plane} (hx : x ∈ B.rect) :
    Tendsto (fun m : ℕ => B.power m x) atTop (𝓝 0) := by
  have h {a y : ℝ} (ha : 0 < a) (hy : |y| < a) :
      Tendsto (fun m : ℕ => ((y/a)^2)^m) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) (by rwa [abs_div,abs_of_pos ha,div_lt_one ha]) (by decide)
  simpa only [zero_add,power] using (h B.ha hx.1).add (h B.hb hx.2)

theorem large {x : Plane} (hx : x ≠ B.o) {d : ℕ → ℝ} (hp : ∀ n, 0 < d n)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ m in atTop, (d m)^m < B.power m x := by
  by_cases h : x.1 = B.o.1
  · have h' : x.2 ≠ B.o.2 := fun he => hx (Prod.ext h he)
    have hh : 0 < ((x.2 - B.o.2)/B.b)^2 := sq_pos_of_ne_zero
      (div_ne_zero (sub_ne_zero.mpr h') B.hb.ne')
    filter_upwards [hd.eventually (gt_mem_nhds hh),eventually_gt_atTop 0] with m hm hn
    exact (pow_lt_pow_left₀ hm (hp m).le hn.ne').trans_le
      (le_add_of_nonneg_left (by positivity))
  · have hh : 0 < ((x.1 - B.o.1)/B.a)^2 := sq_pos_of_ne_zero
      (div_ne_zero (sub_ne_zero.mpr h) B.ha.ne')
    filter_upwards [hd.eventually (gt_mem_nhds hh),eventually_gt_atTop 0] with m hm hn
    exact (pow_lt_pow_left₀ hm (hp m).le hn.ne').trans_le
      (le_add_of_nonneg_right (by positivity))

theorem measurable_rect : MeasurableSet B.rect := by
  exact (isOpen_lt (by fun_prop : Continuous (fun x : Plane => |x.1-B.o.1|))
    (continuous_const (y := B.a))).measurableSet.inter
    (isOpen_lt (by fun_prop : Continuous (fun x : Plane => |x.2-B.o.2|))
      (continuous_const (y := B.b))).measurableSet

theorem band {μ : Measure Plane} [IsFiniteMeasure μ] [NullSingletonClass μ] {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ l : ℝ, 0 < l ∧
      μ.real (B.rect \ B.power m ⁻¹' Ioo l (1/2)) < ε := by
  obtain ⟨d,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let E (m : ℕ) := B.rect \ B.power m ⁻¹' Ioo ((d m)^m) (1/2)
  have hm (m : ℕ) : MeasurableSet (E m) :=
    B.measurable_rect.diff (measurableSet_Ioo.preimage (B.power_smooth m).continuous.measurable)
  let f (m : ℕ) := (E m).indicator (fun _ => (1:ℝ))
  have hconv : Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 (∫ _ : Plane, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun m => (measurable_const.indicator (hm m)).aestronglyMeasurable)
      (integrable_const _) (fun m => Eventually.of_forall ?_) ?_
    · intro x
      by_cases hx : x ∈ E m <;> simp [f,hx]
    · have hz : ∀ᵐ x ∂μ, x ≠ B.o := by
        rw [ae_iff]
        simp
      filter_upwards [hz] with x hx
      apply tendsto_const_nhds.congr'
      by_cases hr : x ∈ B.rect
      · filter_upwards [B.large hx hp hd,
          (B.small hr).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with m hl hu
        exact (indicator_of_notMem (show x ∉ E m from fun h => h.2 ⟨hl,hu⟩) _).symm
      · exact Eventually.of_forall fun m => (indicator_of_notMem
          (show x ∉ E m from fun h => hr h.1) _).symm
  rw [integral_zero] at hconv
  obtain ⟨m,hm',he'⟩ := ((eventually_gt_atTop 0).and (hconv.eventually (gt_mem_nhds he))).exists
  refine ⟨m,hm',(d m)^m,pow_pos (hp m) m,?_⟩
  simpa only [f,integral_indicator_const _ (hm m),smul_eq_mul,mul_one] using he'

end SingleControl.Hamilton.Box
