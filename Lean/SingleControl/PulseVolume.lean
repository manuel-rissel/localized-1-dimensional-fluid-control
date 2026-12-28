module

public import SingleControl.PulseRegion
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Change of variables and the physical test

The derivative of the physical Dirichlet test times the chart Jacobian
is minus its outward normal derivative at the wall. A clamp beyond the
collar leaves all physical pairings unchanged.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ : ℝ} {A E : Set Plane} {ξ : Plane → ℝ}

namespace Frame
variable (f : Frame L)

def normal (ξ : Plane → ℝ) (s : ℝ) := fderiv ℝ ξ (f.point s) (f.n s)

def trace (ξ : Plane → ℝ) (s d : ℝ) := f.J s d * ξ (f.chart s d)

def test (ξ : Plane → ℝ) (δ s d : ℝ) := f.trace ξ s (min d δ)

def traceD (ξ : Plane → ℝ) (s d : ℝ) := -f.k s * ξ (f.chart s d) +
  f.J s d * fderiv ℝ ξ (f.chart s d) (-f.n s)

lemma trace_derivative (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (s d : ℝ) :
    HasDerivAt (f.trace ξ s) (f.traceD ξ s d) d := by
  have h₁ : HasDerivAt (f.J s) (-f.k s) d := by
    simpa only [mul_one] using! (((hasDerivAt_id' d).const_mul (f.k s)).const_sub 1)
  exact h₁.fun_mul ((hξ.differentiable (by simp) (f.chart s d)).hasFDerivAt.comp_hasDerivAt
    d (f.dd s d))

lemma wall_test (hδ : 0 < δ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hw : ∀ s, ξ (f.point s) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ WallTest (f.test ξ δ) (f.normal ξ) C := by
  have h₁ := hξ.continuous
  have h₂ := hξ.continuous_fderiv (by simp)
  have hc : Continuous (Function.uncurry (f.traceD ξ)) := by
    unfold Function.uncurry traceD J chart
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc 0 δ) hc.continuousOn
  have hn := (norm_nonneg _).trans (hC (0,0) ⟨⟨le_rfl,f.length.le⟩,le_rfl,hδ.le⟩)
  have hb (s d : ℝ) (hd : d ∈ Icc 0 δ) : |f.traceD ξ s d| ≤ C := by
    have hp : Function.Periodic (fun s => f.traceD ξ s d) L := by
      intro x
      simp only [traceD,f.periodK x,f.add_period,f.add_period_J,f.periodN x]
    have he := hp.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
    rw [toIcoMod_add_toIcoDiv_zsmul] at he
    rw [he]
    simpa [Function.uncurry] using hC (toIcoMod f.length 0 s,d)
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length s),hd⟩
  have hv (s : ℝ) : f.trace ξ s 0 = 0 := by simp [trace,hw]
  refine ⟨C,hn,?_,?_,?_,?_⟩
  · apply Continuous.measurable
    unfold Function.uncurry test trace J chart
    fun_prop
  · intro s
    rw [test,min_eq_left hδ.le,hv]
  · intro s
    have ht : f.traceD ξ s 0 = -f.normal ξ s := by simp [traceD,hw,J,normal]
    refine ((f.trace_derivative hξ s 0).congr_deriv ht).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hδ] with d hd
    rw [test,min_eq_left hd.le]
  · intro s d hd
    let v := min d δ
    have hv' : 0 < v := lt_min hd hδ
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (f.trace ξ s) (f.traceD ξ s) hv'
      (fun x _ => (f.trace_derivative hξ s x).continuousAt.continuousWithinAt)
      (fun x _ => f.trace_derivative hξ s x)
    have hh := hb s y ⟨hy.1.le,hy.2.le.trans (min_le_right _ _)⟩
    rw [he,hv,sub_zero,sub_zero,abs_div,abs_of_pos hv'] at hh
    exact ((div_le_iff₀ hv').mp hh).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hn)

end Frame

namespace Tube
variable {f : Frame L} (T : Tube f A E δ)
include T

lemma volume_formula (g : Plane → ℝ) (hg : IntegrableOn g A) :
    (∫ x in f.map '' strip L δ, g x) =
      ∫ s in Ico (0:ℝ) L, ∫ d in Ioo (0:ℝ) δ, f.J s d * g (f.chart s d) := by
  have hs : MeasurableSet (strip L δ) := measurableSet_Ico.prod measurableSet_Ioo
  have hsub : f.map '' strip L δ ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [T.part]
    exact subset_union_left
  let F := fun x => |(fderiv ℝ f.map x).det| • g (f.map x)
  have hi : IntegrableOn F (strip L δ) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      (fun x _ => (f.diff x).hasFDerivAt.hasFDerivWithinAt) T.injective g).mp (hg.mono_set hsub)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ => (f.diff x).hasFDerivAt.hasFDerivWithinAt) T.injective]
  change (∫ x in Ico (0:ℝ) L ×ˢ Ioo (0:ℝ) δ, F x) = _
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [setIntegral_prod F hi]
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
  have hj := T.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  have he : (fderiv ℝ f.map (s,d)).det = f.J s d := f.jacobian s d
  simp only [F,he,abs_of_pos hj,smul_eq_mul]
  rfl

end Tube
end SingleControl.Pulse.Cartesian
