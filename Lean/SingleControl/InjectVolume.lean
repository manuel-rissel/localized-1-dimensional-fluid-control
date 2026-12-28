module
public import SingleControl.InjectDepth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The volume of a thin strip from integration by parts -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 340000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d : Plane → ℝ} {r : ℝ}

def density (d : Plane → ℝ) (r : ℝ) (x : Plane) :=
  1/(1+(d x/r)^2) * ‖gradient d x‖^2

theorem Depth.identity (h : Depth Ω d) (hr : 0 < r) :
    (∫ x, density d r x) = -(∫ x, transition r (d x) * divergence (gradient d) x) := by
  let q := transition r ∘ d
  have hq : ContDiff ℝ ∞ q := (contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_id.div_const r))).comp h.smooth
  have hk : HasCompactSupport q := h.compact.comp_left (show transition r 0 = 0 by simp [transition])
  have hm := hq.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume.restrict (univ : Set Plane)) hk
  have he := gradient_zeroTrace q hq hk (subset_univ _) _ hm.coeFn_toLp.symm
    (gradient d) (smooth_gradient h.smooth) (compact_gradient h.compact)
  rw [← setIntegral_univ (f := density d r),← setIntegral_univ
    (f := fun x => transition r (d x)*divergence (gradient d) x)]
  refine Eq.trans (integral_congr_ae ?_) (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · have ha := gradTest_ae univ q hq hk
    filter_upwards [ha] with x hx
    rw [hx]
    unfold q
    rw [chain_gradient h.smooth (transition_deriv hr _),real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rfl
  · have ha := hm.coeFn_toLp
    filter_upwards [ha] with x hx
    rw [hx]
    rfl

theorem Depth.integral (h : Depth Ω d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, (∫ x, density d r x) ≤ C*r := by
  let v := divergence (gradient d)
  have hv : Integrable v := (divergence_smooth (smooth_gradient h.smooth)).continuous.integrable_of_hasCompactSupport (divergence_compact (compact_gradient h.compact))
  refine ⟨(Real.pi/2)*(∫ x, ‖v x‖),mul_nonneg (by positivity)
    (integral_nonneg (fun _ => norm_nonneg _)),fun r hr => ?_⟩
  rw [h.identity hr]
  refine (neg_le_abs _).trans ?_
  have ht (x : Plane) : ‖transition r (d x)*v x‖ ≤ (r*(Real.pi/2))*‖v x‖ := by
    rw [norm_mul,transition,norm_mul,Real.norm_of_nonneg hr.le,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply abs_le.mpr
    constructor
    · simpa using neg_le_neg (Real.arctan_lt_pi_div_two (-(d x/r))).le
    · exact (Real.arctan_lt_pi_div_two _).le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hv.norm.const_mul _) (Eventually.of_forall ht)).trans_eq ?_
  rw [integral_const_mul]
  ring

def strip (Ω : Set Plane) (d : Plane → ℝ) (r : ℝ) := Ω ∩ {x | |d x| ≤ r}

theorem Depth.strip_measurable (h : Depth Ω d) (dom : Domain Ω Γ) (r : ℝ) :
    MeasurableSet (strip Ω d r) :=
  dom.isOpen.measurableSet.inter (measurableSet_le h.smooth.continuous.abs.measurable
    measurable_const)

theorem Depth.volume_bound (h : Depth Ω d) (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, volume.real (strip Ω d r) ≤ C*r := by
  obtain ⟨C,hC,hc⟩ := h.integral
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [h.near dom,self_mem_nhdsWithin] with r hn hr
  have hr' : 0 < r := hr
  have hv : Continuous (fun x => 1/(1+(d x/r)^2)) :=
    continuous_const.div (continuous_const.add ((h.smooth.continuous.div_const r).pow 2))
      (fun x => (show (1:ℝ)+(d x/r)^2 ≠ 0 by positivity))
  have hd : Continuous (density d r) := hv.mul ((continuous_gradient h.smooth).norm.pow 2)
  have hg : HasCompactSupport (fun x => ‖gradient d x‖^2) :=
    (compact_gradient h.compact).comp_left (g := fun z : Vec => ‖z‖^2) (by simp)
  have hs : HasCompactSupport (density d r) :=
    hg.mul_left (f := fun x => 1/(1+(d x/r)^2))
  have hi : Integrable (density d r) := hd.integrable_of_hasCompactSupport hs
  have hl : (∫ _ in strip Ω d r, (1:ℝ)/8) ≤ ∫ x in strip Ω d r, density d r x := by
    have hfin : volume (strip Ω d r) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) dom.bounded.measure_lt_top
    refine integral_mono_ae (integrableOn_const hfin.ne)
      hi.integrableOn (ae_restrict_of_forall_mem (h.strip_measurable dom r) ?_)
    intro x hx
    have h₁ : |d x| ≤ r := hx.2
    have h₂ := hn x hx.1 h₁
    have h₃ : |d x/r| ≤ 1 := by rw [abs_div,abs_of_pos hr']; exact (div_le_one hr').mpr h₁
    have h₄ : (d x/r)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    unfold density
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [h₄,h₂])
  rw [setIntegral_const,smul_eq_mul] at hl
  have hh := hl.trans ((setIntegral_le_integral hi
    (Eventually.of_forall fun x => by unfold density; positivity)).trans (hc r hr'))
  linarith

end SingleControl.Injection
