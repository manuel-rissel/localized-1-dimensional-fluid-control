module

public import SingleControl.CollarFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform physical speed and the quadratic estimate away from the wall
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open Real SingleControl.Cone.Rough

namespace Profile

variable {L R δ h c : ℝ} {Ω E : Set Plane} {f : Frame L} (p : Profile L R)

def speed (f : Frame L) (v : Sample) : Plane :=
  let s := v.1.1.1
  let d := v.1.1.2
  let h := v.1.2
  let z := v.2.1.1
  let x := v.2.2.1
  let y := v.2.2.2
  let D := p.S s * z * x * (h * deriv p.cut.χ d - p.V s * p.cut.χ d)
  let S := p.cut.χ d * z * ((h * deriv p.S s - d * deriv p.V s * p.S s) * x + p.S s * deriv p.Q s * y)
  (-D) • f.T s + (S / f.J s d) • (-f.n s)

theorem speed_continuous (b : Band f Ω E δ R) (c : ℝ) :
    ContinuousOn (p.speed f) (box L δ c p.n) := by
  have h₁ := (smooth_deriv p.smS).continuous
  have h₂ := (smooth_deriv p.smV).continuous
  have h₃ := (smooth_deriv p.smQ).continuous
  have h₄ := (smooth_deriv p.cut.smooth).continuous
  have hS := p.smS.continuous
  have hV := p.smV.continuous
  have hχ := p.cut.smooth.continuous
  have hk := f.smoothK.continuous
  have hn := f.smooth_normal.continuous
  intro v hv
  have h₀ : 0 < 1 - f.k v.1.1.1 * v.1.1.2 := p.jac b c v hv
  apply ContinuousAt.continuousWithinAt
  unfold speed Frame.J Frame.T rotate
  fun_prop (disch := positivity)

theorem speed_formula (b : Band f Ω E δ R) (hh : 0 < h) (c s d : ℝ) (hd : d ∈ Ioo 0 δ) :
    Extension.field (p.physical f h) (f.chart s d) =
      (h*exp (-(c*(d/h)))) • p.speed f (p.sample c h s d) := by
  have hj := b.tube.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  rw [p.velocity_formula b hh s hd]
  simp only [Fs,Fd,speed,sample,p.factor c h s d,smul_add,smul_smul,div_mul_cancel₀ _ hj.ne']
  congr 2 <;> ring

theorem speed_estimate (b : Band f Ω E δ R) (hc : p.Rate c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ s, ∀ d ∈ Ioo 0 δ,
      ‖Extension.field (p.physical f h) (f.chart s d)‖ ≤ M*h*exp (-(c*(d/h))) := by
  obtain ⟨M,hM,hm⟩ := p.sample_bound hc (p.speed_continuous b c)
  refine ⟨M,hM,?_⟩
  intro h hh s d hd
  have hz : toIcoMod f.length 0 s ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
  rw [← reduce_label f s d]
  change ‖Extension.field (p.physical f h) (f.chart (toIcoMod f.length 0 s) d)‖ ≤ _
  rw [p.speed_formula b hh.1 c _ d hd,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos hh.1 (exp_pos _)),mul_assoc M,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hm h hh _ hz d (Ioo_subset_Icc_self hd))
    (mul_pos hh.1 (exp_pos _)).le

theorem bounds (b : Band f Ω E δ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ω,
      ‖Extension.field (p.physical f h) x‖ ≤ M*h ∧
      ∀ r > 0, x ∉ inner f r → ‖Extension.field (p.physical f h) x‖ ≤ M*h^2/r := by
  obtain ⟨c,hc⟩ := p.rate
  obtain ⟨B,hB,hb⟩ := p.speed_estimate b hc
  have hp := hc.1
  refine ⟨B+B/c,by positivity,?_⟩
  intro h hh x hx
  have hh' := hh.1
  rw [← b.regular,b.tube.part] at hx
  rcases hx with ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩|he
  · have he := hb h hh s d hd
    have h₁ := hd.1
    constructor
    · exact he.trans ((mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hh'.le))
    intro r hr hx
    have h₀ : r ≤ d := le_of_not_gt fun ht => hx
      (chart_mem f s (show |d| ≤ r by rw [abs_of_pos h₁]; exact ht.le))
    apply he.trans
    rw [exp_neg,← div_eq_mul_inv]
    calc
      _ ≤ B*h / (c*(r/h)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₀ hh'.le) hp.le).trans
          ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
      _ = B/c*h^2/r := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (sq_nonneg _)) hr.le
  · rw [p.velocity_core b h he,norm_zero]
    exact ⟨by positivity,fun r hr _ => by positivity⟩

end Profile
end SingleControl.CollarWave
