module
public import SingleControl.InjectFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prescribed profile and linear dependence of the signal -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {φ : Plane → ℝ} {a : Fin (n+1) → ℝ → ℝ} {g : H Ω}

theorem trace_congr (dom : Domain Ω Γ) (h : LiftGraph x g φ)
    (hψ : ContDiff ℝ ∞ ψ) (he : EqOn φ ψ (frontier Ω)) :
    LiftGraph x g ψ := by
  obtain ⟨hφ,p,G,hp,hx,hg⟩ := h
  have hs : ContDiff ℝ ∞ (ψ-φ) := hψ.sub hφ
  let v := continuous_mem dom hs.continuous
  let D := continuous_mem dom (continuous_gradient hs)
  have ht := smooth_graph dom hs (fun x hx => sub_eq_zero.mpr (he hx).symm)
    v.coeFn_toLp D.coeFn_toLp
  refine ⟨hψ,_,_,hp.sub ht,?_,?_⟩
  · filter_upwards [hx,Lp.coeFn_sub p (v.toLp _),v.coeFn_toLp] with y h₁ h₂ h₃
    rw [h₁,h₂,Pi.sub_apply,h₃,Pi.sub_apply]
    abel
  · filter_upwards [hg,Lp.coeFn_sub G (D.toLp _),D.coeFn_toLp] with y h₁ h₂ h₃
    have hd : gradient (ψ-φ) y = gradient ψ y - gradient φ y := by
      change gradMap (fderiv ℝ (ψ-φ) y) = gradMap (fderiv ℝ ψ y) - gradMap (fderiv ℝ φ y)
      rw [fderiv_sub (hψ.differentiable (by simp) y) (hφ.differentiable (by simp) y),map_sub]
    rw [h₁,h₂,Pi.sub_apply,h₃,hd]
    abel

theorem Realized.trace {dom : Domain Ω Γ} {F : Reset.Drive Ω d}
    (h : Realized dom ψ a d r v x F z) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ G, Vorticity dom (r^2) x (fun t => F (d-r^2+t))
      (fun t y => signal r (train a v) t * ψ y) z G := by
  obtain ⟨u,G,hu,hz⟩ := h
  refine ⟨G,hz.initial,hz.continuous,?_,hz.dissipation,hz.flux,hz.equation⟩
  filter_upwards [hz.gradient] with t ht
  exact trace_congr dom ht (contDiff_const.mul hψ) (fun y hy => by rw [hu hy])

def signals (a : Fin (n+1) → ℝ → ℝ) (A r : ℝ) (h : Fin (n+1) → Plane → ℝ)
    (q : Fin (n+1) → Scalar Ω) : (Fin (n+1) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun v := signal r (train a (command Ω A h q v))
  map_add' v v' := by
    funext t
    simp [signal,train,command,smul_add,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' c v := by
    funext t
    simp only [signal,train,command,RingHom.id_apply,smul_comm A c,map_smul,
      Pi.smul_apply,smul_eq_mul]
    simp [← mul_div_assoc,Finset.mul_sum,mul_assoc]

end SingleControl.Injection
