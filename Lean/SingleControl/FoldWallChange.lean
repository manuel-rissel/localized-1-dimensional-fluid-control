module
public import SingleControl.FoldWallTrace
import Planar.WallData.Normal
import Planar.Travel.Arclength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pulled-back normal and stream under a rigid map -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied SingleControl.Reflection
open Planar.InletProof (flux flux_in flux_out)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ D : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {x : Plane}

/-- The action on Euclidean vectors is measured in the Euclidean norm.
The product coordinates on Plane are used for the differential. -/
def vectorPush (S : Move) : Vec →ₗᵢ[ℝ] Vec where
  toLinearMap := vectorEquiv.toLinearMap.comp (S.L.toLinearMap.comp vectorEquiv.symm.toLinearMap)
  norm_map' := by
    intro v
    change ‖vector (S.L (v 0,v 1))‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he : S.e^2 = 1 := by rcases S.sign with h|h <;> norm_num [h]
    simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp [vector,Move.L,flip_apply,Separate.rotation,Rigidity.Rigid.linear,mul_pow,he]
    linear_combination ((v 0)^2+(v 1)^2) * S.R.unit

def push (S : Move) : Vec ≃ₗᵢ[ℝ] Vec :=
  LinearIsometryEquiv.ofSurjective (vectorPush S)
    ((vectorPush S).toLinearMap.surjective_of_injective (vectorPush S).injective)

theorem turn_push (S : Move) (v : Vec) :
    push S (turn v) = S.e • turn (push S v) := by
  change vector (S.L (turn v 0, turn v 1)) = S.e • turn (vector (S.L (v 0,v 1)))
  ext i
  fin_cases i <;> simp [vector,Move.L,flip_apply,Separate.rotation,Rigidity.Rigid.linear]
  · rcases S.sign with h|h <;> rw [h] <;> ring
  · ring_nf; simp

theorem gradient_pull (S : Move) {ψ : Plane → ℝ} (hs : ContDiff ℝ ∞ ψ) (x : Plane) :
    gradient (ψ ∘ S.act) x = (push S).symm (gradient ψ (S.act x)) := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨w,rfl⟩ := vectorEquiv.surjective v
  rw [← (push S).inner_map_map (vectorEquiv w) ((push S).symm _),
    LinearIsometryEquiv.apply_symm_apply]
  have hp : push S (vectorEquiv w) = vector (S.L w) := by
    change vector (S.L (vectorEquiv.symm (vectorEquiv w))) = _
    rw [vectorEquiv.symm_apply_apply]
  rw [hp,vectorEquiv_apply,Planar.WallData.gradient_pair,Planar.WallData.gradient_pair,
    fderiv_comp _ (hs.differentiable (by simp) _) (S.derivative _).differentiableAt,
    (S.derivative x).fderiv,ContinuousLinearMap.comp_apply]

/-- Only the orthogonal derivative and its orientation enter the
transport of the prescribed stream data. -/
structure Pullback (f : Plane → Plane) (e : ℝ) where
  A : Vec ≃ₗᵢ[ℝ] Vec
  smooth : ContDiff ℝ ∞ f
  orient : e = 1 ∨ e = -1
  spin : ∀ v, A (turn v) = e • turn (A v)
  chain : ∀ {ψ : Plane → ℝ}, ContDiff ℝ ∞ ψ → ∀ y,
    gradient (ψ ∘ f) y = A (gradient ψ (f y))

def Move.pullback (S : Move) : Pullback S.act S.e where
  A := (push S).symm
  smooth := S.smooth
  orient := S.sign
  chain := gradient_pull S
  spin := by
    intro v
    apply (push S).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,turn_push,
      LinearIsometryEquiv.apply_symm_apply,smul_smul,
      show S.e * S.e = 1 by rcases S.sign with h|h <;> simp [h],one_smul]

def mirrorPullback (S : Mirror) : Pullback S.act (-1) where
  A := S.L
  smooth := S.act_regular
  orient := Or.inr rfl
  spin := fun v => by rw [neg_one_smul,S.anti]
  chain := fun h x => S.pull_gradient h x

theorem Pullback.transfer {f : Plane → Plane} {e C : ℝ}
    (P : Pullback f e) {ψ : Plane → ℝ} (hs : ContDiff ℝ ∞ ψ) (hD : IsOpen D)
    (h : ∀ y ∈ D, ψ (f y) = e * ψ y + C) (hx : x ∈ closure D) :
    P.A (Jgrad ψ (f x)) = Jgrad ψ x := by
  have he : EqOn (gradient (ψ ∘ f)) (fun z => e • gradient ψ z) D := by
    intro z hz
    have he' : ψ ∘ f =ᶠ[𝓝 z] (fun y => e * ψ y + C) :=
      (hD.eventually_mem hz).mono fun y hy => h y hy
    apply ext_inner_left ℝ
    intro v
    obtain ⟨w,rfl⟩ := vectorEquiv.surjective v
    rw [vectorEquiv_apply,real_inner_smul_right,Planar.WallData.gradient_pair,
      Planar.WallData.gradient_pair,he'.fderiv_eq,fderiv_add_const]
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A w)
      (fderiv_const_mul (hs.differentiable (by simp) z) e)
  have ht := he.closure (smooth_gradient (hs.comp P.smooth)).continuous
    ((smooth_gradient hs).continuous.const_smul e) hx
  rw [Jgrad,Jgrad,P.spin,← P.chain hs,ht,map_smul,smul_smul,
    show e*e = 1 by rcases P.orient with h|h <;> simp [h],one_smul]

end SingleControl.Fold
