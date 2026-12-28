module

public import SingleControl.PulseOrdinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients before and after scaling a pulse

The physical Laplacian in collar coordinates has unit normal diffusion
and bounded lower order coefficients. The drift consists of the components
of the fixed velocity multiplied by the pulse amplitude. The normal component
has the opposite sign to the outward flux at zero depth.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real

variable {b a r : ℝ → ℝ} {L δ B ρ t s z : ℝ}

/-- Coefficients of ∂dd + μ ∂ss + λ ∂s + κ ∂d and U ∂s + V ∂d.
Here U and V already contain the fixed pulse amplitude. -/
structure Geometry (r : ℝ → ℝ) (δ B : ℝ) where
  diffusion : ℝ → ℝ → ℝ
  tangent : ℝ → ℝ → ℝ
  normal : ℝ → ℝ → ℝ
  U : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  zero : ∀ x, V x 0 = -r x
  bounds : ∀ x, ∀ d ∈ Icc 0 (2*δ),
    0 ≤ diffusion x d ∧ diffusion x d ≤ B ∧ |tangent x d| ≤ B ∧ |normal x d| ≤ B ∧
    |U x d| ≤ B ∧ |V x d| ≤ B ∧ DifferentiableAt ℝ (V x) d ∧ |deriv (V x) d| ≤ B

namespace Geometry
variable (g : Geometry r δ B)

lemma mismatch (s : ℝ) {d : ℝ} (hd : d ∈ Icc 0 (2*δ)) :
    |r s + g.V s d| ≤ B*d := by
  have h := (convex_Icc (0:ℝ) (2*δ)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (g.bounds s x hx).2.2.2.2.2.2.1)
    (fun x hx => (show ‖deriv (g.V s) x‖ ≤ B by
      simpa using (g.bounds s x hx).2.2.2.2.2.2.2)) (x := 0)
    ⟨le_rfl,hd.1.trans hd.2⟩ hd
  rw [Real.norm_eq_abs,g.zero,sub_neg_eq_add,add_comm,Real.norm_eq_abs,sub_zero,
    abs_of_nonneg hd.1] at h
  exact h

def α (ρ s z : ℝ) := ρ^2 * g.diffusion s (ρ*z)
def β (b : ℝ → ℝ) (ρ t s z : ℝ) := ρ^2 * g.tangent s (ρ*z) - ρ * b t * g.U s (ρ*z)
def γ (b : ℝ → ℝ) (ρ t s z : ℝ) := ρ * g.normal s (ρ*z) - b t * g.V s (ρ*z)

theorem coeff (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (hB : 0 ≤ B) (hb : |b t| ≤ B)
    (s : ℝ) (hz : z ∈ Ioo 0 (2*(δ/ρ))) :
    Coeff ρ (B+B^2) (r s * b t) z (g.α ρ s z) (g.β b ρ t s z) (g.γ b ρ t s z) := by
  have hd : ρ*z ∈ Icc 0 (2*δ) := by
    refine ⟨mul_nonneg hρ.le hz.1.le,?_⟩
    have hh := hz.2.le
    rw [← mul_div_assoc] at hh
    rw [mul_comm]
    exact (le_div_iff₀ hρ).mp hh
  obtain ⟨hμ,hμ',hTan,hκ,hU,hV,_⟩ := g.bounds s _ hd
  have hρ' : ρ^2 ≤ ρ := by nlinarith
  have hN : |ρ * g.normal s (ρ*z)| ≤ ρ*B := by
    rw [abs_mul,abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hκ hρ.le
  refine ⟨mul_nonneg (sq_nonneg _) hμ,?_,?_,?_,?_⟩
  · exact (mul_le_mul hρ' hμ' hμ hρ.le).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hρ.le)
  · unfold β
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ),abs_of_pos hρ]
    exact (add_le_add (mul_le_mul hρ' hTan (abs_nonneg _) hρ.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left hb hρ.le) hU (abs_nonneg _)
        (by positivity))).trans_eq (by ring)
  · unfold γ
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (b t),sq]
    exact add_le_add (hN.trans (mul_le_of_le_one_left hB h₁))
      (mul_le_mul hb hV (abs_nonneg _) hB)
  · unfold γ
    rw [show r s * b t - (ρ * g.normal s (ρ*z) - b t * g.V s (ρ*z)) =
      b t * (r s + g.V s (ρ*z)) - ρ * g.normal s (ρ*z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (b t)]
    refine (add_le_add (mul_le_mul hb (g.mismatch s hd) (abs_nonneg _) hB) hN).trans ?_
    have hz' := hz.1
    linarith [mul_nonneg (mul_nonneg hρ.le hB) hz'.le,mul_nonneg hρ.le (sq_nonneg B)]

end Geometry
end SingleControl.Pulse.Cylinder
