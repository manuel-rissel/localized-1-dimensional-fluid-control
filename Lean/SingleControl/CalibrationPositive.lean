module
public import SingleControl.PulseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A positive half-line packet at the end of the preparation slot -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

theorem nonneg (c : Cell b r) (hb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ b t)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) : 0 ≤ c.H t z := by
  apply neg_nonpos.mp
  apply maximum_halfline (u := fun t z => -c.H t z) (uz := fun t z => -c.Hz t z)
    c.cont.neg _ _ _ _ _ ht hz
  · intro x hx
    rw [c.init _ hx,neg_zero]
  · intro x hx
    rw [c.wall x hx]
    exact neg_nonpos.mpr (hb x hx)
  · intro ε hε
    have h : Tendsto (fun y : ℝ => c.C * exp (-y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul c.C
    filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually (gt_mem_nhds hε)] with y hy hy'
    exact fun s hs => ((neg_le_abs _).trans (c.decay s hs y hy).1).trans_lt hy'
  · exact fun s hs x hx => (c.space s (Ioo_subset_Icc_self hs) x hx).neg
  · intro s hs x hx he
    refine ⟨_,_,(c.time s hs x hx).neg,(c.pde s (Ioo_subset_Icc_self hs) x hx).neg,?_⟩
    rw [neg_eq_zero.mp he,mul_zero,sub_zero]

def bump (d y : ℝ) := (y * (d-y))^2
def first (d y : ℝ) := 2 * (y * (d-y)) * (d-2*y)
def second (d y : ℝ) := 2 * (d-2*y)^2 - 4 * (y * (d-y))

theorem dbump (d y : ℝ) : HasDerivAt (bump d) (first d y) y := by
  have h := ((hasDerivAt_id' y).fun_mul ((hasDerivAt_id' y).const_sub d)).pow 2
  unfold bump first
  convert h using 1
  ring

theorem dfirst (d y : ℝ) : HasDerivAt (first d) (second d y) y := by
  have h := (((hasDerivAt_id' y).fun_mul ((hasDerivAt_id' y).const_sub d)).const_mul 2).fun_mul
    (((hasDerivAt_id' y).const_mul 2).const_sub d)
  unfold first second
  convert h using 1
  ring

def rate (R d : ℝ) := R^2 + 16/d^2 + 1

theorem subsolution (hd : 0 < d) {a y : ℝ} (ha : |a| ≤ R) (hy : y ∈ Ioo 0 d) :
    -(rate R d) * bump d y < second d y + a * first d y := by
  let g := y*(d-y)
  let q := d-2*y
  have hg : 0 < g := mul_pos hy.1 (sub_pos.mpr hy.2)
  have h : q^2 = d^2 - 4*g := by unfold g q; ring
  have he : (d-4*g/d)^2 = d^2 - 8*g + 16/d^2*g^2 := by field_simp; ring
  have he' := mul_nonneg (sub_nonneg.mpr (sq_le_sq.mpr
    (ha.trans (le_abs_self _)))) (sq_nonneg g)
  change -(R^2 + 16/d^2 + 1)*g^2 < 2*q^2-4*g + a*(2*g*q)
  linarith only [he,he',h,sq_nonneg (d-4*g/d),sq_nonneg (q+a*g),sq_pos_of_pos hg]

theorem left_derivative {f : ℝ → ℝ} {a : ℝ} (hs : s < t)
    (hm : ∀ x ∈ Icc s t, f x ≤ f t) (hd : HasDerivAt f a t) : 0 ≤ a := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Icc_mem_nhdsLT hs] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm x hx)) (sub_nonpos.mpr hx.2)

theorem compare (c : Cell b r) (hb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ b t)
    (hR : ∀ t ∈ Icc (0:ℝ) 1, |r*b t| ≤ R)
    (hs : s ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (hK : 0 < K)
    (hini : ∀ y ∈ Icc 0 d, K*bump d y ≤ c.H s y)
    (hz : z ∈ Icc 0 d) (ht : t ∈ Ioo s 1) :
    K*exp (rate R d * (s-t))*bump d z ≤ c.H t z := by
  let w := fun x => K*exp (rate R d * (s-x))
  let v := fun p : ℝ × ℝ => w p.1*bump d p.2 - c.H p.1 p.2
  have hw : Continuous w := by unfold w; fun_prop
  have hv : Continuous v :=
    ((hw.comp continuous_fst).mul
      ((show Continuous (bump d) by unfold bump; fun_prop).comp continuous_snd)).sub c.cont
  have hmem : (t,z) ∈ Icc s t ×ˢ Icc 0 d := ⟨⟨ht.1.le,le_rfl⟩,hz⟩
  by_contra! he
  obtain ⟨⟨τ,y⟩,⟨hτ,hy⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(t,z),hmem⟩ hv.continuousOn
  have hp : 0 < w τ * bump d y - c.H τ y :=
    lt_of_lt_of_le (show 0 < v (t,z) from sub_pos.mpr he) (hm hmem)
  have hτ' : τ ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le hτ.1,hτ.2.trans_lt ht.2⟩
  have hh := Ioo_subset_Icc_self hτ'
  have hs' : s < τ := by
    refine lt_of_le_of_ne hτ.1 fun he' => ?_
    rw [← he'] at hp
    simp only [w,sub_self,mul_zero,exp_zero,mul_one] at hp
    exact (hini y hy).not_gt (sub_pos.mp hp)
  have hy' : y ∈ Ioo 0 d := by
    have hb' := lt_of_le_of_lt (nonneg c hb hh hy.1) (sub_pos.mp hp)
    constructor
    · exact lt_of_le_of_ne hy.1 (fun he' => by simp [bump,← he'] at hb')
    · exact lt_of_le_of_ne hy.2 (fun he' => by simp [bump,he'] at hb')

  have hm' : IsMaxOn (fun x => v (τ,x)) (Icc 0 d) y :=
    fun x hx => hm (a := (τ,x)) ⟨hτ,hx⟩
  have hc : Continuous (fun x => v (τ,x)) := hv.comp (continuous_const.prodMk continuous_id)
  have hd' := fun (x : ℝ) (hx : x ∈ Ioo 0 d) =>
    ((dbump d x).const_mul (w τ)).sub (c.space τ hh x hx.1)
  have ha := ((dfirst d y).const_mul (w τ)).sub (c.pde τ hh y hy'.1)
  have hxx := second_max (g := fun x => w τ * first d x - c.Hz τ x) hy' hm' hc hd' ha
  have hw' : HasDerivAt w (w τ * -(rate R d)) τ := by
    have h := ((((hasDerivAt_id' τ).const_sub s).const_mul (rate R d)).exp).const_mul K
    unfold w
    convert h using 1
    ring
  have ht' := left_derivative (f := fun t => v (t,y)) hs'
    (fun x hx => hm (a := (x,y)) ⟨⟨hx.1,hx.2.trans hτ.2⟩,hy⟩)
    ((hw'.mul_const (bump d y)).sub (c.time τ hτ' y hy'.1))
  have hpos : 0 < w τ := mul_pos hK (exp_pos _)
  have hn := mul_lt_mul_of_pos_left (subsolution hd (hR τ hh) hy') hpos
  have he' := congrArg (fun q => r*b τ*q) hxx.1
  linarith only [hn,ht',he',hxx.2]

/-- Strict positivity survives until the end of the slot even when the
wall input vanishes on an entire final interval. -/
theorem terminal_positive (c : Cell b r) (hb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ b t)
    (hs : s ∈ Ioo (0:ℝ) 1) (he : 0 < b s) :
    ∃ d > 0, ∀ z ∈ Ioo 0 d, 0 < c.H 1 z := by
  have ht := Ioo_subset_Icc_self hs
  have h : ∀ᶠ z in 𝓝 (0:ℝ), b s/2 < c.H s z :=
    (c.H_cont s).continuousAt.eventually (lt_mem_nhds (by rw [c.wall _ ht]; exact half_lt_self he))
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := d)).exists_bound_of_continuousOn
    (f := bump d) (by apply Continuous.continuousOn; unfold bump; fun_prop)
  let K := (b s/2) / (|B|+1)
  have hK : 0 < K := by unfold K; positivity
  have hi (z) (hz : z ∈ Icc 0 d) : K*bump d z ≤ c.H s z := by
    have hb' := (le_abs_self (bump d z)).trans ((hB z hz).trans ((le_abs_self B).trans
      (le_add_of_nonneg_right zero_le_one)))
    have hz' : b s/2 < c.H s z := hsub hz
    refine (mul_le_mul_of_nonneg_left hb' hK.le).trans ?_
    rw [show K*(|B|+1) = b s/2 by unfold K; field_simp]
    exact hz'.le
  have hR (t) (ht : t ∈ Icc (0:ℝ) 1) : |r*b t| ≤ |r| * c.C := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [c.wall t ht] using (c.decay t ht 0 le_rfl).1
  refine ⟨d,hd,fun z hz => ?_⟩
  have hv : Continuous (fun t => c.H t z) := c.cont.comp (continuous_id.prodMk continuous_const)
  have hw : Continuous (fun t => K*exp (rate (|r| * c.C) d * (s-t))*bump d z) := by fun_prop
  have hg := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hp : 0 < bump d z := sq_pos_of_pos hg
  refine lt_of_lt_of_le (show 0 < K*exp (rate (|r| * c.C) d * (s-1))*bump d z by positivity) ?_
  apply le_of_tendsto_of_tendsto (hw.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto)
    (hv.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto)
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht'
    using compare c hb hR hs hd hK hi (Ioo_subset_Icc_self hz) ht'

end SingleControl.Calibration
