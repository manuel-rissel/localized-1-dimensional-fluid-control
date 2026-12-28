module
public import SingleControl.Levels
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The rounded rectangles of the averaging lemma -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton.Box
open Real LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable (B : Box) {m : ℕ}

def polar (x : Plane) : ℂ := ⟨(x.1-B.o.1)/B.a,(x.2-B.o.2)/B.b⟩

theorem ray_exists {x : Plane} (hx : x ≠ B.o) : ∃ t d, 0 < d ∧ B.point t d = x := by
  have hz : B.polar x ≠ 0 := by
    intro he
    apply hx
    have h := congrArg Complex.re he
    have h' := congrArg Complex.im he
    simp [polar,div_eq_zero_iff,B.ha.ne',B.hb.ne',sub_eq_zero] at h h'
    exact Prod.ext h h'
  refine ⟨(B.polar x).arg,‖B.polar x‖,norm_pos_iff.mpr hz,?_⟩
  have hn := (norm_pos_iff.mpr hz).ne'
  have ha := B.ha.ne'
  have hb := B.hb.ne'
  ext <;> simp only [point,ray,Complex.cos_arg hz,Complex.sin_arg,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,show (B.polar x).re = (x.1-B.o.1)/B.a from rfl,
    show (B.polar x).im = (x.2-B.o.2)/B.b from rfl] <;> field_simp <;> ring

def power (m : ℕ) (x : Plane) : ℝ :=
  (((x.1 - B.o.1)/B.a)^2)^m + (((x.2 - B.o.2)/B.b)^2)^m

def profile (m : ℕ) (t : ℝ) : ℝ := (cos t ^ 2)^m + (sin t ^ 2)^m

def density (m : ℕ) (t : ℝ) := (profile m t) ^ (m:ℝ)⁻¹

def energy (m : ℕ) (x : Plane) := (B.power m x) ^ (m:ℝ)⁻¹

theorem profile_pos (m : ℕ) (t : ℝ) : 0 < profile m t := by
  unfold profile
  rcases lt_or_eq_of_le (sq_nonneg (cos t)) with h|h
  · positivity
  · have hs : 0 < sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    positivity

theorem positive (m : ℕ) (t : ℝ) : 0 < density m t :=
  Real.rpow_pos_of_pos (profile_pos m t) _

theorem periodic (m : ℕ) : Function.Periodic (density m) π :=
  fun t => by simp [density,profile]

theorem smooth (m : ℕ) : Differentiable ℝ (density m) := by
  have h : ContDiff ℝ ∞ (profile m) := by unfold profile; fun_prop
  exact (h.rpow_const_of_ne (p := (m:ℝ)⁻¹)
    (fun t => (profile_pos m t).ne')).differentiable (by simp)

theorem power_value (m : ℕ) (t d : ℝ) :
    B.power m (B.point t d) = (d^2)^m * profile m t := by
  have hx : ((B.point t d).1-B.o.1)/B.a = d*cos t := by
    simp only [point,ray,Prod.fst_add,Prod.smul_fst,smul_eq_mul,add_sub_cancel_left]
    field_simp [B.ha.ne']
  have hy : ((B.point t d).2-B.o.2)/B.b = d*sin t := by
    simp only [point,ray,Prod.snd_add,Prod.smul_snd,smul_eq_mul,add_sub_cancel_left]
    field_simp [B.hb.ne']
  simp only [power,profile,hx,hy,mul_pow,mul_add]

theorem energy_value (hm : 0 < m) (t d : ℝ) :
    B.energy m (B.point t d) = d^2 * density m t := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [energy,B.power_value,Real.mul_rpow (by positivity) (profile_pos m t).le,
    ← Real.rpow_natCast_mul (sq_nonneg d),mul_inv_cancel₀ hp,Real.rpow_one]
  rfl

end SingleControl.Hamilton.Box
