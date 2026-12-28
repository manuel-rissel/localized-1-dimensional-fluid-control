module

public import SingleControl.CollarProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The scaled field of the approximate wave, including metric errors
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1100000

open WavePacket WavePacket.Word Real

variable {L R δ h d : ℝ} {Ω E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

theorem Cut.flat (χ : Cut R) (hd : |d| < R/4) : deriv χ.χ d = 0 := by
  have he : χ.χ =ᶠ[𝓝 d] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hd)] with t ht
    exact χ.one t (le_of_lt ht)
  rw [he.deriv_eq,deriv_const]

namespace Profile
variable (p : Profile L R)

def leading (z : Scale L) (h s d : ℝ) : Plane :=
  (deriv p.Q s*p.S s*p.V s*p.X (p.Q s/h)*p.tail h s d,
   z.ρ s*deriv p.Q s*p.S s*deriv p.X (p.Q s/h)*p.tail h s d)

def deviation (z : Scale L) (f : Frame L) (v : Sample) : Plane :=
  let s := v.1.1.1
  let d := v.1.1.2
  let e := v.2.1.1
  let u := v.2.1.2
  let x := v.2.2.1
  let y := v.2.2.2
  ((deriv p.Q s * p.S s * p.V s * x * f.k s * u) / f.J s d,
    (deriv z.ρ s * p.S s * p.V s * x * u +
      z.ρ s * ((deriv p.S s * e - deriv p.V s * p.S s * u) * x +
        deriv p.Q s * p.S s * y * f.k s * u)) / f.J s d)

theorem deviation_continuous (b : Band f Ω E δ R) (c : ℝ) (z : Scale L) :
    ContinuousOn (p.deviation z f) (box L δ c p.n) := by
  have h₁ := (smooth_deriv p.smS).continuous
  have h₂ := (smooth_deriv p.smV).continuous
  have h₃ := (smooth_deriv p.smQ).continuous
  have h₄ := (smooth_deriv z.smooth).continuous
  have hS := p.smS.continuous
  have hV := p.smV.continuous
  have hz := z.smooth.continuous
  have hk := f.smoothK.continuous
  intro v hv
  have h₀ : 0 < 1 - f.k v.1.1.1 * v.1.1.2 := p.jac b c v hv
  apply ContinuousAt.continuousWithinAt
  unfold deviation Frame.J
  fun_prop (disch := positivity)

theorem leading_model (P : Projection w z f R) (χ : Cut R)
    (ha : w.Matches z (tsupport l.a.toFun)) (h s : ℝ) (hd : |d| < R/4) :
    (w.packet z χ l ha).leading z h s d =
      l.velocity (P.B (f.chart s d)) (P.scaled h (f.chart s d)) := by
  rw [P.scale_chart h s d hd,P.slow s d hd,Leg.velocity,field_formula]
  simp only [leading,tail,Wall.packet,X,Prod.smul_mk,smul_eq_mul]
  rw [show -(|(l.n:ℝ)| * z.ρ s) * d/h = -|(l.n:ℝ)| * (z.ρ s*d/h) by ring]
  congr 1 <;> ring

theorem pushed (P : Projection w z f R) (hq : p.Q = w.q)
    (b : Band f Ω E δ R) (hh : 0 < h) (c s : ℝ) (hd : 0 < d) (hr : |d| < R/4) :
    fderiv ℝ P.P (f.chart s d) (Extension.field (p.physical f h) (f.chart s d)) -
      h • p.leading z h s d =
    (h^2*exp (-(c*(d/h)))) • p.deviation z f (p.sample c h s d) := by
  have ht : d ∈ Ioo 0 δ := ⟨hd,by linarith [b.small,b.positive,le_abs_self d]⟩
  have hj := b.tube.regular s d ⟨hd.le,by linarith [ht.2]⟩
  rw [p.velocity_formula b hh s ht,map_add,map_smul,P.tangent s d hr,map_smul,P.normal s d hr,← hq]
  simp only [Fs,Fd,p.cut.one d hr.le,p.cut.flat hr,leading,deviation,sample,
    p.factor c h s d,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk_sub_mk]
  generalize exp (-(c*(d/h))) = a
  generalize exp (-(p.V s-c)*(d/h)) = e
  generalize p.X (p.Q s/h) = x
  generalize deriv p.X (p.Q s/h) = y
  ext <;> simp only <;> field_simp <;> unfold Frame.J <;> ring

end Profile
end SingleControl.CollarWave
