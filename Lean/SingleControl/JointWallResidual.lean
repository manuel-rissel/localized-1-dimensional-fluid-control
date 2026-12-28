module
public import SingleControl.JointWallTime

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Viscosity scaling of the weak spatial residual and curl -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


def reduced (ν : ℝ) (F : ℝ → H Ω) (t : ℝ) := (ν^2)⁻¹ • F (t/ν)

theorem scaled_jet (ν : ℝ) (u : H1 Ω) (i : Fin 3) :
    ∀ᵐ x ∂volume.restrict Ω, (ν • u : H1 Ω).val i x = ν • u.val i x := by
  change ∀ᵐ x ∂volume.restrict Ω, (ν • u.val : Jet Ω) i x = ν • u.val i x
  rw [PiLp.smul_apply]
  exact Lp.coeFn_smul _ _

theorem scaled_curl (ν : ℝ) {u : H1 Ω} (h : IsCurl u q) : IsCurl (ν • u) (ν • q) := by
  filter_upwards [h,Lp.coeFn_smul ν q,scaled_jet ν u 1,scaled_jet ν u 2] with x hx ht h₁ h₂
  rw [ht,Pi.smul_apply,hx,h₁,h₂,PiLp.smul_apply,PiLp.smul_apply,smul_sub]

theorem scaled_residual (hν : 0 < ν) (V : H Ω) (u : H1 Ω) (F : ℝ → H Ω)
    (ψ : Plane → Vec) (hα : deriv (slow ν α) (ν*t) = deriv α t / ν) :
    residual ν (ν • V) (ν • u) (F t) ψ α t =ᵐ[volume.restrict Ω] fun x =>
      ν^2 * residual 1 V u (reduced ν F (ν*t)) ψ (slow ν α) (ν*t) x := by
  have hg : reduced ν F (ν*t) = (ν^2)⁻¹ • F t := by
    rw [reduced,mul_div_cancel_left₀ _ hν.ne']
  have ha : slow ν α (ν*t) = α t := by rw [slow,mul_div_cancel_left₀ _ hν.ne']
  filter_upwards [Lp.coeFn_smul ν V,Lp.coeFn_smul (ν^2)⁻¹ (F t),
    scaled_jet ν u (0 : Fin 2).succ,scaled_jet ν u (1 : Fin 2).succ] with x hv hf h₁ h₂
  simp only [Spatial.residual,hg,hα,ha,Fin.sum_univ_two,hv,hf,h₁,h₂,Pi.smul_apply,PiLp.smul_apply,
    real_inner_smul_left,smul_eq_mul]
  field_simp

end SingleControl.JointWall
