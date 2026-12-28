module

public import SingleControl.PulseCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential decay of a passive packet

On a full collar the outer trace of the normalized packet only needs a
constant bound. Comparison with a sum of two heat barriers gives exponential
decay on the inner half of the collar, uniformly in the tangential diffusion.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real

variable {D K L t s z : ℝ} {u : Field}

def opposite (u : Field) : Field := fun q x y => -u q x y

def Jet.opposite (j : Jet u D t s z) : Jet (opposite u) D t s z where
  time := -j.time
  tangent := -j.tangent
  normal := -j.normal
  ss := -j.ss
  zz := -j.zz
  dt := j.dt.neg
  ds v := (j.ds v).neg
  dz v hv := (j.dz v hv).neg
  dss := j.dss.neg
  dzz := j.dzz.neg

lemma Jet.opposite_res (j : Jet u D t s z) (α β γ : ℝ) :
    j.opposite.res α β γ = -j.res α β γ := by
  simp only [res,Jet.opposite,Pi.neg_apply]
  ring

/-- A passive equation on the rescaled cylinder. -/
structure Passive (u : Field) (D L K : ℝ) : Prop where
  length : 0 < L
  nn : 0 ≤ K
  valid : Valid D L u
  init : ∀ x, ∀ y ∈ Icc 0 D, u 0 x y = 0
  inner : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |u q x 0| ≤ K
  outer : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |u q x D| ≤ K
  pde : ∀ q ∈ Ioo (0:ℝ) 1, ∀ x, ∀ y ∈ Ioo 0 D, ∃ j : Jet u D q x y,
    ∃ α β γ : ℝ, 0 ≤ α ∧ |γ| ≤ K ∧ j.res α β γ = 0

namespace Passive

def A (K t z : ℝ) := K * exp ((K+1)*t-z)
def B (K D t z : ℝ) := K * exp ((K+1)*t+z-D)
def W (K D : ℝ) : Field := fun t _ z => A K t z + B K D t z

def jet (K D t s z : ℝ) : Jet (W K D) D t s z where
  time := (K+1) * W K D t s z
  tangent := fun _ => 0
  normal := fun y => -A K t y + B K D t y
  ss := 0
  zz := W K D t s z
  dt := by
    have f := ((((hasDerivAt_id' t).const_mul (K+1)).sub_const z).exp).const_mul K
    have g := (((((hasDerivAt_id' t).const_mul (K+1)).add_const z).sub_const D).exp).const_mul K
    refine (f.fun_add g).congr_deriv ?_
    unfold W A B
    ring
  ds v := hasDerivAt_const v _
  dz v _ := by
    have f := (((hasDerivAt_id' v).const_sub ((K+1)*t)).exp).const_mul K
    have g := ((((hasDerivAt_id' v).const_add ((K+1)*t)).sub_const D).exp).const_mul K
    refine (f.fun_add g).congr_deriv ?_
    unfold A B
    ring
  dss := hasDerivAt_const s _
  dzz := by
    have f := (((hasDerivAt_id' z).const_sub ((K+1)*t)).exp).const_mul K
    have g := ((((hasDerivAt_id' z).const_add ((K+1)*t)).sub_const D).exp).const_mul K
    refine (f.neg.fun_add g).congr_deriv ?_
    unfold W A B
    ring

lemma super (hK : 0 ≤ K) (α β γ : ℝ) (hγ : |γ| ≤ K) :
    0 ≤ (jet K D t s z).res α β γ := by
  have h₁ : 0 ≤ A K t z := by unfold A; positivity
  have h₂ : 0 ≤ B K D t z := by unfold B; positivity
  simp only [Jet.res,jet,W,mul_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hγ).1 h₁,
    mul_le_mul_of_nonneg_right (abs_le.mp hγ).2 h₂]

variable (p : Passive u D L K)
include p

lemma flip : Passive (opposite u) D L K where
  length := p.length
  nn := p.nn
  valid := ⟨p.valid.1.neg,fun q hq y hy x => congrArg Neg.neg (p.valid.2 q hq y hy x)⟩
  init x y hy := by simp [opposite,p.init x y hy]
  inner q hq x := by simpa [opposite] using p.inner q hq x
  outer q hq x := by simpa [opposite] using p.outer q hq x
  pde q hq x y hy := by
    obtain ⟨j,α,β,γ,hα,hγ,hj⟩ := p.pde q hq x y hy
    exact ⟨j.opposite,α,β,γ,hα,hγ,by rw [Jet.opposite_res,hj,neg_zero]⟩

lemma one_side (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : z ∈ Icc 0 D) :
    u t s z ≤ W K D t s z := by
  have hK := p.nn
  have hw : Valid D L (W K D) :=
    ⟨Continuous.continuousOn (by unfold W A B; fun_prop),fun _ _ _ _ _ => rfl⟩
  have h₀ : u t s z - W K D t s z ≤ 0 + 0*t := by
    refine upper p.length le_rfl (p.valid.sub hw) ?_ ?_ ?_ ?_ ht s hz
    · intro x y hy
      rw [p.init x y hy,sub_nonpos]
      unfold W A B
      positivity
    · intro q hq x
      rw [sub_nonpos]
      refine ((le_abs_self _).trans (p.inner q hq x)).trans ?_
      unfold W A B
      refine (le_mul_of_one_le_right hK ?_).trans (le_add_of_nonneg_right (by positivity))
      exact one_le_exp_iff.mpr (by nlinarith [hq.1])
    · intro q hq x
      rw [sub_nonpos]
      refine ((le_abs_self _).trans (p.outer q hq x)).trans ?_
      unfold W A B
      refine (le_mul_of_one_le_right hK ?_).trans (le_add_of_nonneg_left (by positivity))
      exact one_le_exp_iff.mpr (by nlinarith [hq.1])
    · intro q hq x y hy
      obtain ⟨j,α,β,γ,hα,hγ,hj⟩ := p.pde q hq x y hy
      exact ⟨j.sub (jet K D q x y),α,β,γ,hα,by
        rw [Jet.sub_res,hj,sub_nonpos]; exact super hK α β γ hγ⟩
  linarith

/-- Decay up to and including the midpoint of the collar. -/
theorem decay (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hz : 0 ≤ z) (hd : 2*z ≤ D) :
    |u t s z| ≤ (2*K * exp (K+1)) * exp (-z) := by
  have hK := p.nn
  have hz' : z ∈ Icc 0 D := ⟨hz,by linarith⟩
  have h : |u t s z| ≤ W K D t s z :=
    abs_le.mpr ⟨neg_le.mp (p.flip.one_side ht s hz'),p.one_side ht s hz'⟩
  refine h.trans ?_
  rw [W,A,B,mul_assoc (2*K),← exp_add]
  have h₁ : exp ((K+1)*t-z) ≤ exp (K+1 + -z) := exp_le_exp.mpr (by nlinarith [ht.2])
  have h₂ : exp ((K+1)*t+z-D) ≤ exp (K+1 + -z) := exp_le_exp.mpr (by nlinarith [ht.2])
  linarith [mul_le_mul_of_nonneg_left h₁ hK,mul_le_mul_of_nonneg_left h₂ hK]

end Passive
end SingleControl.Pulse.Cylinder
