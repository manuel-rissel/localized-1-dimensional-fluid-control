module

public import SingleControl.Translations
import Mathlib.Tactic.LinearCombination

/-! # Curvature in the bracket test for the two orientations -/
@[expose] public noncomputable section
namespace SingleControl.Rigidity

structure Jet where
  s : ℝ
  d : ℝ
  ss : ℝ
  sd : ℝ
  dd : ℝ

namespace Jet
variable {u v u' v' : Jet} {κ κ' e : ℝ}

def Harmonic (κ : ℝ) (u : Jet) : Prop := u.dd = κ * u.d - u.ss

def Matches (e : ℝ) (u u' : Jet) : Prop :=
  u'.s = u.s ∧ u'.d = e * u.d ∧ u'.ss = e * u.ss ∧ u'.sd = u.sd

def H (u v : Jet) := u.s * v.d - u.d * v.s

def corrected (u v : Jet) := u.sd * v.d - u.d * v.sd + u.ss * v.s - u.s * v.ss

def normal (κ : ℝ) (u v : Jet) := 2 * κ * H u v + corrected u v

/-- The input functions are the tangential and inward coordinate
derivatives evaluated along a fixed normal ray. -/
theorem differentiated (hu : Harmonic κ u) (hv : Harmonic κ v)
    {a b c d : ℝ → ℝ} (ha : HasDerivAt a u.sd 0) (hb : HasDerivAt b u.dd 0)
    (hc : HasDerivAt c v.sd 0) (hd : HasDerivAt d v.dd 0)
    (ha₀ : a 0 = u.s) (hb₀ : b 0 = u.d) (hc₀ : c 0 = v.s) (hd₀ : d 0 = v.d) :
    HasDerivAt (fun t => (a t*d t - b t*c t) / (1 - κ*t)) (normal κ u v) 0 := by
  have hm := ((ha.mul hd).sub (hb.mul hc)).div
    (((hasDerivAt_id' (0:ℝ)).const_mul κ).const_sub 1) (by simp)
  convert hm using 1
  unfold Harmonic at hu hv
  simp only [Pi.sub_apply,Pi.mul_apply,ha₀,hb₀,hc₀,hd₀,hu,hv,normal,H,corrected]
  ring

theorem oriented (hu : Matches e u u') (hv : Matches e v v') :
    H u' v' = e * H u v ∧ corrected u' v' = e * corrected u v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hv
  simp only [H,corrected,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  constructor <;> ring

theorem curvature (he : e ^ 2 = 1) (hu : Matches e u u') (hv : Matches e v v')
    (hh : H u v ≠ 0) (hb : normal κ u v = e * normal κ' u' v') : κ = κ' := by
  obtain ⟨h₁,h₂⟩ := oriented hu hv
  unfold normal at hb
  rw [h₁,h₂] at hb
  apply mul_right_cancel₀ hh
  linear_combination hb / 2 + (κ' * H u v + corrected u v / 2) * he

/-- Tangential boundary derivative one for the first probe. The other
trace vanishes near this point and has a nonzero normal response. -/
theorem curvature_of_bump (he : e ^ 2 = 1) (hu : Matches e u u') (hv : Matches e v v')
    (ha : u.s = 1) (hz : v.s = 0) (hd : v.d ≠ 0)
    (hb : normal κ u v = e * normal κ' u' v') : κ = κ' :=
  curvature he hu hv (by simpa [H,ha,hz] using hd) hb

end Jet
end SingleControl.Rigidity
