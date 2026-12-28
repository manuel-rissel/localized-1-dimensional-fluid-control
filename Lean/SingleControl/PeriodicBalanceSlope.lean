module
public import SingleControl.WeakTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Simultaneous differentiation for a separable family of tests -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

def primitiveAt (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, f s

def averageSlope (f : ℝ → ℝ) (t h : ℝ) : ℝ :=
  h⁻¹ * (primitiveAt f (t+h) - primitiveAt f t)

theorem derivative_iff (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (primitiveAt f) (f t) t ↔ Tendsto (averageSlope f t) (𝓝[≠] 0) (𝓝 (f t)) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rfl

theorem slope_integral {f : ℝ → ℝ} (hf : Integrable f) (t h : ℝ) :
    averageSlope f t h = h⁻¹ * ∫ s in t..t+h, f s := by
  rw [averageSlope,primitiveAt,primitiveAt,
    intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]

theorem slope_mono {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (he : f ≤ᵐ[volume] g) (t h : ℝ) : averageSlope f t h ≤ averageSlope g t h := by
  rw [slope_integral hf,slope_integral hg]
  rcases le_total 0 h with hh|hh
  · exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae
      (by linarith : t ≤ t+h) hf.intervalIntegrable hg.intervalIntegrable he) (inv_nonneg.mpr hh)
  conv_lhs => rw [intervalIntegral.integral_symm]
  conv_rhs => rw [intervalIntegral.integral_symm]
  exact mul_le_mul_of_nonpos_left (neg_le_neg (intervalIntegral.integral_mono_ae
    (by linarith : t+h ≤ t) hf.intervalIntegrable hg.intervalIntegrable he)) (inv_nonpos.mpr hh)

variable {X : Type} [MetricSpace X] {F : ℝ → X → ℝ} {A : ℝ → ℝ}

theorem slope_bound (hf : ∀ x, Integrable (fun t => F t x)) (ha : Integrable A)
    (he : ∀ᵐ t, ∀ v w, |F t v - F t w| ≤ A t * dist v w)
    (v w : X) (t h : ℝ) :
    averageSlope (fun s => F s v) t h ≤
      averageSlope (fun s => F s w) t h + averageSlope A t h * dist v w := by
  have hx := (hf w).add (ha.mul_const (dist v w))
  refine le_trans (slope_mono (hf v) hx ?_ t h) (le_of_eq ?_)
  · filter_upwards [he] with r hr
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hr v w))
  rw [slope_integral hx,slope_integral (hf w),slope_integral ha]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hf w).intervalIntegrable
    (ha.mul_const _).intervalIntegrable,intervalIntegral.integral_mul_const]
  ring

theorem pass_derivative (hf : ∀ x, Integrable (fun t => F t x)) (ha : Integrable A)
    (he : ∀ᵐ t, ∀ v w, |F t v - F t w| ≤ A t * dist v w)
    {t : ℝ} (hd : ∀ v w, |F t v - F t w| ≤ A t * dist v w)
    (hA : HasDerivAt (primitiveAt A) (A t) t)
    {D : Set X} (hD : ∀ x ∈ D, HasDerivAt (primitiveAt (fun s => F s x)) (F t x) t)
    {x : X} (hx : x ∈ closure D) :
    HasDerivAt (primitiveAt (fun s => F s x)) (F t x) t := by
  obtain ⟨a,haD,hl⟩ := mem_closure_iff_seq_limit.mp hx
  have hlim : Tendsto (fun n => F t (a n)) atTop (𝓝 (F t x)) := by
    have hh := (hl.dist (tendsto_const_nhds (x := x))).const_mul (A t)
    rw [dist_self,mul_zero] at hh
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hd _ _) hh)
  have he' := (hl.dist (tendsto_const_nhds (x := x))).const_mul (A t)
  rw [dist_self,mul_zero] at he'
  have h₁ := (derivative_iff A t).mp hA
  have h₂ n := (derivative_iff _ t).mp (hD (a n) (haD n))
  rw [derivative_iff,tendsto_order]
  constructor
  · intro b hb
    have hh := hlim.sub he'
    rw [sub_zero] at hh
    obtain ⟨n,hn⟩ := (hh.eventually (lt_mem_nhds hb)).exists
    filter_upwards [((h₂ n).sub (h₁.mul_const (dist (a n) x))).eventually
      (lt_mem_nhds hn)] with h h'
    exact h'.trans_le (sub_le_iff_le_add.mpr (slope_bound hf ha he (a n) x t h))
  · intro b hb
    have hh := hlim.add he'
    rw [add_zero] at hh
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hb)).exists
    filter_upwards [((h₂ n).add (h₁.mul_const (dist (a n) x))).eventually
      (gt_mem_nhds hn)] with h h'
    exact (slope_bound hf ha he x (a n) t h).trans_lt (by rwa [dist_comm x])

theorem simultaneous (hf : ∀ x, Integrable (fun t => F t x)) (ha : Integrable A)
    (he : ∀ᵐ t, ∀ v w, |F t v - F t w| ≤ A t * dist v w)
    {D : Set X} (hc : D.Countable) :
    ∀ᵐ t, ∀ x ∈ closure D, HasDerivAt (primitiveAt (fun s => F s x)) (F t x) t := by
  have hD : ∀ᵐ t, ∀ x ∈ D, HasDerivAt (primitiveAt (fun s => F s x)) (F t x) t :=
    (ae_ball_iff hc).mpr fun x _ =>
      (LocallyIntegrable.ae_hasDerivAt_integral (hf x).locallyIntegrable).mono fun _ h => h 0
  filter_upwards [he,hD,LocallyIntegrable.ae_hasDerivAt_integral ha.locallyIntegrable] with t ht hd' ha'
  exact fun _ hx => pass_derivative hf ha he ht (ha' 0) hd' hx

end SingleControl.PeriodicBalance
