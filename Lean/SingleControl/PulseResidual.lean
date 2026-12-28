module

public import SingleControl.PulseTemplate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the leading normal terms

The normal drift agrees with the cell parameter times the pulse up to
an error of size proportional to the physical depth and the pulse radius.
Both tangential terms are small and the first normal derivative absorbs
the possible linear growth of the drift error in scaled depth.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real Filter Topology

variable {b a r : ℝ → ℝ} {L D t s z K ρ : ℝ}

private def Bdd (u : Field) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ s, ∀ z : ℝ, 0 ≤ z → |u t s z| ≤ C

private lemma Bdd.add {u v : Field} (hu : Bdd u) (hv : Bdd v) :
    Bdd (fun t s z => u t s z + v t s z) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,k⟩ := hv
  exact ⟨C+D,by positivity,fun t ht s z hz =>
    (abs_add_le _ _).trans (add_le_add (h t ht s z hz) (k t ht s z hz))⟩

private lemma Bdd.mul {u v : Field} (hu : Bdd u) (hv : Bdd v) :
    Bdd (fun t s z => u t s z * v t s z) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,k⟩ := hv
  refine ⟨C*D,by positivity,fun t ht s z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h t ht s z hz) (k t ht s z hz) (abs_nonneg _) hC

private lemma Bdd.period {f : ℝ → ℝ} (hL : 0 < L) (hf : Continuous f)
    (hp : Function.Periodic f L) : Bdd (fun _ x _ => f x) := by
  obtain ⟨C,hC,h⟩ := periodic_bound hL hf hp
  exact ⟨C,hC,fun _ _ s _ _ => h s⟩

/-- Pointwise coefficient estimates in scaled collar coordinates. -/
structure Coeff (ρ K v z α β γ : ℝ) : Prop where
  nn : 0 ≤ α
  diffusion : α ≤ ρ*K
  transport : |β| ≤ ρ*K
  drift : |γ| ≤ K
  mismatch : |v-γ| ≤ ρ*K*(1+z)

namespace Profiles
variable (p : Profiles b a r L)

private lemma bh (n : ℕ) :
    Bdd (fun t s z => iteratedDeriv n (p.H t z) (r s)) := by
  obtain ⟨R,hR,hr⟩ := periodic_bound p.length p.smoothR.continuous p.periodicR
  obtain ⟨C,hC,h⟩ := Cell.parameter_derivatives p.shape.cells p.shape.smooth n hR
  refine ⟨C,hC,fun t ht s z hz => ?_⟩
  exact (h (r s) (hr s) t ht z hz).1.trans (mul_le_of_le_one_right hC
    (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))

private lemma tangential : Bdd p.ds ∧ Bdd p.dss := by
  obtain ⟨ha,ha'⟩ := contDiff_infty_iff_deriv.mp p.smoothA
  obtain ⟨hr,hr'⟩ := contDiff_infty_iff_deriv.mp p.smoothR
  obtain ⟨ha₁,ha₂⟩ := contDiff_infty_iff_deriv.mp ha'
  obtain ⟨hr₁,hr₂⟩ := contDiff_infty_iff_deriv.mp hr'
  have h₀ := Bdd.period p.length p.smoothA.continuous p.periodicA
  have h₁ := Bdd.period p.length ha'.continuous (periodic_deriv ha p.periodicA)
  have h₂ := Bdd.period p.length ha₂.continuous
    (periodic_deriv ha₁ (periodic_deriv ha p.periodicA))
  have k₁ := Bdd.period p.length hr'.continuous (periodic_deriv hr p.periodicR)
  have k₂ := Bdd.period p.length hr₂.continuous
    (periodic_deriv hr₁ (periodic_deriv hr p.periodicR))
  have f₀ := p.bh 0
  have f₁ := p.bh 1
  have f₂ := p.bh 2
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at f₀ f₁ f₂
  exact ⟨(h₁.mul f₀).add (h₀.mul (f₁.mul k₁)),
    ((h₂.mul f₀).add (h₁.mul (f₁.mul k₁))).add
      ((h₁.mul (f₁.mul k₁)).add (h₀.mul (((f₂.mul k₁).mul k₁).add (f₁.mul k₂))))⟩

lemma decay :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ s, ∀ z : ℝ, 0 ≤ z →
      |p.approx t s z| ≤ N * exp (-z) ∧
      |a s * (p.shape.cells (r s)).Hz t z| ≤ N * exp (-z) := by
  obtain ⟨R,hR,hr⟩ := periodic_bound p.length p.smoothR.continuous p.periodicR
  obtain ⟨A,hA,ha⟩ := periodic_bound p.length p.smoothA.continuous p.periodicA
  obtain ⟨C,hC,h⟩ := p.shape.bounded_cells hR
  refine ⟨A*C,by positivity,fun t ht s z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := h (r s) (hr s) t ht z hz
  rw [approx,abs_mul,abs_mul,mul_assoc A]
  exact ⟨mul_le_mul (ha s) h₁ (abs_nonneg _) hA,mul_le_mul (ha s) h₂ (abs_nonneg _) hA⟩

/-- The normalized residual is of order ρ. In the original variables
the corresponding bound has order ρ to the power minus two. -/
theorem residual :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ D : ℝ, ∀ t : ℝ, ∀ ht : t ∈ Ioo (0:ℝ) 1,
      ∀ s z : ℝ, ∀ hz : 0 < z, ∀ ρ K α β γ : ℝ, 0 ≤ ρ → 0 ≤ K →
      Coeff ρ K (r s*b t) z α β γ → |(p.jet D ht s hz).res α β γ| ≤ ρ*K*N := by
  obtain ⟨⟨C,hC,h⟩,⟨D',hD,k⟩⟩ := p.tangential
  obtain ⟨E,hE,e⟩ := p.decay
  refine ⟨E+D'+C,by positivity,fun D t ht s z hz ρ K α β γ hρ hK hc => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have he : (1+z) * exp (-z) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,add_comm]
    exact add_one_le_exp z
  have he' : |(r s*b t-γ) * (a s * (p.shape.cells (r s)).Hz t z)| ≤ ρ*K*E := by
    rw [abs_mul]
    refine (mul_le_mul hc.mismatch (e t ht' s z hz.le).2 (abs_nonneg _) (by positivity)).trans ?_
    rw [show ρ*K*(1+z)*(E*exp (-z)) = ρ*K*E*((1+z)*exp (-z)) by ring]
    exact mul_le_of_le_one_right (by positivity) he
  have h₁ : |α * p.dss t s z| ≤ ρ*K*D' := by
    rw [abs_mul,abs_of_nonneg hc.nn]
    exact mul_le_mul hc.diffusion (k t ht' s z hz.le) (abs_nonneg _) (by positivity)
  have h₂ : |β * p.ds t s z| ≤ ρ*K*C := by
    rw [abs_mul]
    exact mul_le_mul hc.transport (h t ht' s z hz.le) (abs_nonneg _) (by positivity)
  rw [show (p.jet D ht s hz).res α β γ =
      (r s*b t-γ) * (a s * (p.shape.cells (r s)).Hz t z) - α*p.dss t s z - β*p.ds t s z by
        simp only [Jet.res,jet]; ring, mul_add,mul_add]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add he' h₁)) h₂)

end Profiles
end SingleControl.Pulse.Cylinder
