module
public import SingleControl.MeshTrainTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Resolving the two wall signals in the physical L² spaces -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

variable {ψ : ℝ → ℝ} {g₀ g₁ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}

theorem signal_one (hG : JointTrace c φ α g) (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ) :
    ∀ᵐ t ∂time T, g t = α t • q₀ := by
  filter_upwards [hG] with t ht
  apply Lp.ext
  filter_upwards [ht,Lp.coeFn_smul (α t) q₀,h₀] with y h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,smul_eq_mul]

theorem signal_pair
    (hG : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => α t * φ y + β t * ψ y)
    (h₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] φ) (h₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] ψ) :
    ∀ᵐ t ∂time T, g t = α t • q₀ + β t • q₁ := by
  filter_upwards [hG] with t ht
  apply Lp.ext
  filter_upwards [ht,Lp.coeFn_add (α t • q₀) (β t • q₁),Lp.coeFn_smul (α t) q₀,
    Lp.coeFn_smul (β t) q₁,h₀,h₁] with y hy he h₀' h₁' hp hq
  simp only [hy,he,Pi.add_apply,h₀',h₁',Pi.smul_apply,hp,hq,smul_eq_mul]

theorem signals_add
    (hG : ∀ᵐ t ∂time T, ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => α t * φ y + β t * ψ y)
    (ha : JointTrace c φ α g₀) (hb : JointTrace c ψ β g₁) :
    g = g₀ + g₁ := by
  apply Lp.ext
  filter_upwards [hG,ha,hb,Lp.coeFn_add g₀ g₁] with t ht hp hq he
  rw [he,Pi.add_apply]
  apply Lp.ext
  filter_upwards [ht,hp,hq,Lp.coeFn_add (g₀ t) (g₁ t)] with y hy hm hn hw
  simp only [hy,hw,Pi.add_apply,hm,hn]

end SingleControl.Mesh
