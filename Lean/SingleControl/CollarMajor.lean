module

public import SingleControl.CollarCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Adding a fixed smooth majorant to signed oscillations
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word

variable {U : Set ℝ} {L : ℝ}

structure Major (l : Leg U) where
  fixed : Slow U
  coeff : ℝ → Slow U
  positive : ∀ h t, 0 ≤ coeff h t
  identity : ∀ h t, t^2 * coeff h t =
    h^2 * (t^2 * fixed t - l.time * l.a t * trig l.n l.sine (t/h))

private theorem restrict_support (a : Slow U) {p : ℝ → ℝ}
    (h : ∀ x, x ∉ tsupport a.toFun → p x = 0) :
    HasCompactSupport p ∧ tsupport p ⊆ U := by
  have hs : tsupport p ⊆ tsupport a.toFun := by
    apply closure_minimal _ (isClosed_tsupport _)
    exact fun x hx => by_contra fun he => hx (h x he)
  exact ⟨IsCompact.of_isClosed_subset a.compact (isClosed_tsupport _) hs,hs.trans a.inside⟩

theorem major_exists (ho : IsOpen U) (hu : U ⊆ Ioi 0) (l : Leg U) :
    Nonempty (Major l) := by
  obtain ⟨a,ha,h₀⟩ := slow_cutoff ho l.a.compact l.a.inside
  have he (x : ℝ) (h : x ∈ tsupport l.a.toFun) : a x = 1 := (ha x h).self_of_nhds
  let D := fun x => x^2 + (1 - a x)^2
  have hD (x : ℝ) : 0 < D x := by
    by_cases hx : x ∈ U
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hu hx)) (sq_nonneg _)
    simp [D,slow_zero a hx]
    positivity
  let r := fun x => l.time * l.a x / D x
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_const.mul l.a.smooth).div (((contDiff_id (E := ℝ)).pow 2).add
      ((contDiff_const.sub a.smooth).pow 2)) (fun x => (hD x).ne')
  obtain ⟨B,hB⟩ := IsCompact.exists_bound_of_continuousOn
    (show IsCompact (tsupport l.a.toFun) from l.a.compact) hr.continuous.continuousOn
  let m := fun x => |B| * a x
  have hM : ContDiff ℝ ∞ m := contDiff_const.mul a.smooth
  have hm (x : ℝ) : |r x| ≤ m x := by
    by_cases hx : x ∈ tsupport l.a.toFun
    · rw [show m x = |B| by simp [m,he x hx],← Real.norm_eq_abs]
      exact (hB x hx).trans (le_abs_self _)
    simp only [r,m,image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_div,abs_zero]
    exact mul_nonneg (abs_nonneg _) (h₀ x).1
  have hoff (x : ℝ) (hx : x ∉ tsupport a.toFun) : m x = 0 := by
    simp [m,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hm₁,hm₂⟩ := restrict_support a hoff
  let F := fun h x => h^2 * (m x - r x * trig l.n l.sine (x/h))
  have hF (h : ℝ) : ContDiff ℝ ∞ (F h) := by
    have hx := trig_smooth (l.n:ℝ) l.sine
    unfold F
    simp only [div_eq_mul_inv]
    fun_prop
  have h₁ (h : ℝ) : HasCompactSupport (F h) ∧ tsupport (F h) ⊆ U := by
    apply restrict_support a
    intro x hx
    have hx' : r x = 0 := abs_nonpos_iff.mp ((hm x).trans_eq (hoff x hx))
    simp [F,hoff x hx,hx']
  refine ⟨⟨m,hM,hm₁,hm₂⟩,fun h => ⟨F h,hF h,(h₁ h).1,(h₁ h).2⟩,?_,?_⟩
  · intro h x
    apply mul_nonneg (sq_nonneg h)
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (trig_bound _ _ _)).trans (hm x)
  intro h x
  have hx : x^2*r x = l.time*l.a x := by
    by_cases hx : x ∈ tsupport l.a.toFun
    · have hp : 0 < x := hu (l.a.inside hx)
      simp only [r,D,he x hx,sub_self,zero_pow two_ne_zero,add_zero]
      field_simp
    simp [r,image_eq_zero_of_notMem_tsupport hx]
  change x^2 * F h x = h^2 * (x^2*m x - l.time*l.a x * _)
  rw [← hx]
  unfold F
  ring

end SingleControl.CollarWave
