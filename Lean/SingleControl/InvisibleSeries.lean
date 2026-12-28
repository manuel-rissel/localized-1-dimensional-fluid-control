module
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-! # Uniqueness of a discrete exponential expansion

The scalar coefficients are absolutely summable. Holomorphic extension to
the right half-plane permits observation on an arbitrarily short interval.
The least nonzero coefficient would then be recovered at positive infinity.
-/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set Filter
open scoped Topology

variable {ν : ℝ} {b : ℝ → ℝ}

def series (ν : ℝ) (b : ℝ → ℝ) (t : ℝ) := ∑' r, Real.exp (-ν*r*t) * b r

theorem series_analytic (hν : 0 < ν) (hb : Summable b) (hp : ∀ r, b r ≠ 0 → 0 < r) :
    AnalyticOnNhd ℝ (series ν b) (Ioi 0) := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f := fun (r : ℝ) (z : ℂ) => Complex.exp (((-ν*r:ℝ):ℂ) * z) * b r
  have hd (r : ℝ) : DifferentiableOn ℂ (f r) U := by
    unfold f
    fun_prop
  have he (r : ℝ) (z : ℂ) (hz : z ∈ U) : ‖f r z‖ ≤ ‖b r‖ := by
    by_cases h : b r = 0
    · simp [f,h]
    rw [show f r z = _ from rfl,norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (hp r h).le)
        (show 0 < z.re from hz).le))
  have ha := (Complex.differentiableOn_tsum_of_summable_norm hb.norm hd ho he).analyticOnNhd ho
  let F := fun z => ∑' r, f r z
  have hF : series ν b = Complex.reCLM ∘ F ∘ Complex.ofRealCLM := by
    funext t
    change series ν b t = (∑' r, f r t).re
    have e : ((series ν b t : ℝ):ℂ) = ∑' r, f r t := by
      simp only [series,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_exp,f]
    rw [← e,Complex.ofReal_re]
  rw [hF]
  intro t ht
  have h₁ : AnalyticAt ℝ F (Complex.ofRealCLM t) :=
    (ha _ (show (0:ℝ) < (Complex.ofRealCLM t).re from ht)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (h₁.comp (Complex.ofRealCLM.analyticAt _))

theorem recover_coefficient (hν : 0 < ν) (hb : Summable b)
    {L : ℝ} (hL : ∀ r, b r ≠ 0 → L ≤ r) :
    Tendsto (fun t => Real.exp (ν*L*t) * series ν b t) atTop (𝓝 (b L)) := by
  let f := fun t r => Real.exp ((ν*(L-r))*t) * b r
  have he : (fun t => Real.exp (ν*L*t) * series ν b t) = fun t => ∑' r, f t r := by
    funext t
    rw [series,← tsum_mul_left]
    apply tsum_congr
    intro r
    rw [← mul_assoc,← Real.exp_add,show ν*L*t + -ν*r*t = ν*(L-r)*t by ring]
  rw [he]
  let g := fun r => if L = r then b r else 0
  have hg : ∑' r, g r = b L := tsum_ite_eq' _ _
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence hb.norm
  · intro r
    by_cases h : L = r
    · simp [f,g,h]
    by_cases hn : b r = 0
    · simp [f,g,h,hn]
    have hr : ν*(L-r) < 0 := mul_neg_of_pos_of_neg hν (sub_neg.mpr ((hL r hn).lt_of_ne h))
    have ht : Tendsto (fun t => (ν*(L-r))*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hr).mpr tendsto_id
    simpa [f,g,h] using (Real.tendsto_exp_atBot.comp ht).mul_const (b r)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    intro r
    by_cases h : b r = 0
    · simp [f,h]
    rw [show f t r = _ from rfl,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr (hL r h))) ht))

theorem series_unique (hν : 0 < ν) (hb : Summable b) (hp : ∀ r, b r ≠ 0 → 0 < r)
    (hfin : ∀ M : ℝ, {r | b r ≠ 0 ∧ r ≤ M}.Finite)
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ t ∈ Ioo 0 δ, series ν b t = 0) : ∀ r, b r = 0 := by
  have he : EqOn (series ν b) 0 (Ioi 0) := by
    refine (series_analytic hν hb hp).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ioi (mem_Ioi.mpr (half_pos hδ)) ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show δ/2 ∈ Ioo 0 δ from
      ⟨half_pos hδ,half_lt_self hδ⟩)] with t ht using hz t ht
  intro M
  by_contra hm
  let s := hfin M
  have hs : s.toFinset.Nonempty := ⟨M,s.mem_toFinset.mpr ⟨hm,le_rfl⟩⟩
  obtain ⟨L,hl,hL⟩ := s.toFinset.exists_min_image id hs
  have h := s.mem_toFinset.mp hl
  have hmin (r : ℝ) (hr : b r ≠ 0) : L ≤ r := by
    rcases le_total r M with hr'|hr'
    · exact hL r (s.mem_toFinset.mpr ⟨hr,hr'⟩)
    exact h.2.trans hr'
  apply h.1
  apply tendsto_nhds_unique (recover_coefficient hν hb hmin)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [he (mem_Ioi.mpr ht),Pi.zero_apply,mul_zero]

end SingleControl.Invisible
