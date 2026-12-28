module
public import SingleControl.TiedData
public import SingleControl.SeparatePatch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Rigid motions of both orientations in the physical coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

def flipY (e : ℝ) : Plane →L[ℝ] Plane where
  toFun z := (z.1,e*z.2)
  map_add' := by intro x y; ext <;> simp [mul_add]
  map_smul' := by intro t x; ext <;> simp; ring
  cont := by fun_prop

theorem flip_apply (e : ℝ) (x : Plane) : flipY e x = (x.1,e*x.2) := rfl

theorem flip_twice {e : ℝ} (he : e = 1 ∨ e = -1) (x : Plane) :
    flipY e (flipY e x) = x := by rcases he with rfl|rfl <;> simp [flip_apply]

structure Move where
  R : Rigid
  e : ℝ
  sign : e = 1 ∨ e = -1

namespace Move

def L (S : Move) := (flipY S.e).comp (rotation S.R)
def shift (S : Move) := flipY S.e S.R.p
def act (S : Move) (z : Plane) := S.L z + S.shift

variable (S : Move)

theorem eq (x : Plane) : S.act x = flipY S.e (S.R.act x) := by
  unfold Rigid.act
  rw [map_add]
  rfl

theorem smooth : ContDiff ℝ ∞ S.act := S.L.contDiff.add contDiff_const
theorem cont : Continuous S.act := S.smooth.continuous
theorem derivative (x : Plane) : HasFDerivAt S.act S.L x :=
  S.L.hasFDerivAt.add_const S.shift

def inv (x : Plane) : Plane :=
  let y := flipY S.e x - S.R.p
  (S.R.a*y.1 + S.R.b*y.2, -S.R.b*y.1 + S.R.a*y.2)

theorem left (x : Plane) : S.inv (S.act x) = x := by
  rw [S.eq]
  unfold inv
  rw [flip_twice S.sign,Rigid.act,add_sub_cancel_right]
  apply Prod.ext
  · simp only [Rigid.linear]
    linear_combination x.1 * S.R.unit
  · simp only [Rigid.linear]
    linear_combination x.2 * S.R.unit

theorem right (x : Plane) : S.act (S.inv x) = x := by
  rw [S.eq]
  have h (z : Plane) : S.R.linear
      (S.R.a*z.1 + S.R.b*z.2, -S.R.b*z.1 + S.R.a*z.2) = z := by
    apply Prod.ext
    · simp only [Rigid.linear]
      linear_combination z.1 * S.R.unit
    · simp only [Rigid.linear]
      linear_combination z.2 * S.R.unit
  unfold inv Rigid.act
  rw [h,sub_add_cancel,flip_twice S.sign]

def homeo : Plane ≃ₜ Plane where
  toFun := S.act
  invFun := S.inv
  left_inv := S.left
  right_inv := S.right
  continuous_toFun := S.cont
  continuous_invFun := by unfold inv; fun_prop

theorem inj : Function.Injective S.act := S.homeo.injective

def identity : Move := ⟨⟨1,0,0,by simp⟩,1,.inl rfl⟩

theorem identity_act (x : Plane) : identity.act x = x := by
  simp [eq,identity,flip_apply,Rigid.act,Rigid.linear]

theorem identity_L (x : Plane) : identity.L x = x := by
  change flipY 1 (Rigid.linear ⟨1,0,0,by simp⟩ x) = x
  simp [flip_apply,Rigid.linear]

end Move
end SingleControl.Fold

