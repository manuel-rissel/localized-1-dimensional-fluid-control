module

public import SingleControl.PulseResidual
public import SingleControl.PulsePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparison in a physical boundary collar

Normalize the passive packet by multiplying by the pulse radius. Work
on a collar of fixed physical width twice δ. The exponential estimate on
its inner half makes the comparison error small at physical depth δ.
A second comparison on that inner half gives a bounded error for the
original unnormalized amplitude, uniformly in the slot radius.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real Filter Topology MeasureTheory

variable {b a r : ℝ → ℝ} {L D t s z K ρ δ : ℝ} {u : Field}

/-- The normalized passive solution on the full collar. The profile
parameters are a = A φ and r = A q, where A is the fixed amplitude. -/
structure Packet (u : Field) (b a r : ℝ → ℝ) (D L K ρ : ℝ) : Prop where
  nn : 0 ≤ K
  valid : Valid D L u
  init : ∀ x, ∀ y ∈ Icc 0 D, u 0 x y = 0
  wall : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, u q x 0 = a x * b q
  inner : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |a x * b q| ≤ K
  outer : ∀ q ∈ Icc (0:ℝ) 1, ∀ x, |u q x D| ≤ K
  pde : ∀ q ∈ Ioo (0:ℝ) 1, ∀ x, ∀ y ∈ Ioo 0 D, ∃ j : Jet u D q x y,
    ∃ α β γ : ℝ, Coeff ρ K (r x * b q) y α β γ ∧ j.res α β γ = 0

theorem Packet.passive (h : Packet u b a r D L K ρ) (hL : 0 < L) :
    Passive u D L K where
  length := hL
  nn := h.nn
  valid := h.valid
  init := h.init
  inner q hq x := by rw [h.wall q hq x]; exact h.inner q hq x
  outer := h.outer
  pde q hq x y hy := by
    obtain ⟨j,α,β,γ,hc,hj⟩ := h.pde q hq x y hy
    exact ⟨j,α,β,γ,hc.nn,hc.drift,hj⟩

private lemma at_depth (hρ : 0 < ρ) (hδ : 0 < δ) : exp (-(δ/ρ)) ≤ ρ/δ := by
  conv_rhs => rw [← inv_div]
  rw [exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
  linarith [add_one_le_exp (δ/ρ)]

namespace Profiles
variable (p : Profiles b a r L)

/-- The unscaled error on the inner half is bounded by a constant
independent of the radius and the choice of classical packet. -/
theorem comparison (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ u : Field,
      Packet u b a r (2*(δ/ρ)) L K ρ →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ s, ∀ z ∈ Icc 0 (δ/ρ),
        |u t s z - p.approx t s z| ≤ ρ*C := by
  obtain ⟨N,hN,he⟩ := p.residual
  obtain ⟨M,hM,hm⟩ := p.decay
  let J := 2*K*exp (K+1)
  let E := (J+M)/δ
  have hJ : 0 ≤ J := by unfold J; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨E+K*N,by positivity,fun ρ hρ u hu t ht s z hz => ?_⟩
  let D := δ/ρ
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ 2*D := by linarith
  have hC : 0 ≤ ρ*K*N := by positivity
  have h : ρ*E + ρ*K*N*t ≤ ρ*(E+K*N) := by
    linarith [mul_le_of_le_one_right hC ht.2]
  refine le_trans ?_ h
  apply compare p.length hC (hu.valid.restrict hD') p.valid _ _ _ _ ht s hz
  · intro x y hy
    rw [hu.init x y ⟨hy.1,hy.2.trans hD'⟩,approx,H,
      (p.shape.cells (r x)).init y hy.1,mul_zero,sub_zero,abs_zero]
    positivity
  · intro q hq x
    rw [hu.wall q hq x,approx,H,(p.shape.cells (r x)).wall q hq,sub_self,abs_zero]
    positivity
  · intro q hq x
    have h₁ := (hu.passive p.length).decay hq x hD.le le_rfl
    have h₂ := (hm q hq x D hD.le).1
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left (at_depth hρ hδ) (add_nonneg hJ hM)).trans_eq
      (by unfold E; ring)
  · intro q hq x y hy
    obtain ⟨j,α,β,γ,hc,hj⟩ := hu.pde q hq x y ⟨hy.1,hy.2.trans_le hD'⟩
    exact ⟨j.restrict hD',p.jet D hq x hy.1,α,β,γ,hc.nn,hj,he D q hq x y hy.1
      ρ K α β γ hρ.le hK hc⟩

end Profiles

/-- Final physical amplitude restricted to the inner half of the collar. -/
def amplitude (δ : ℝ) (w : ℝ → Field) (ρ s d : ℝ) :=
  if ρ ∈ Ioo 0 δ ∧ d ∈ Ioc 0 δ then w ρ 1 s (d/ρ) / ρ else 0

theorem measurable_amplitude {w : ℝ → Field} (hδ : 0 < δ)
    (h : ∀ ρ ∈ Ioo 0 δ, Valid (2*(δ/ρ)) L (w ρ)) (ρ : ℝ) :
    Measurable (Function.uncurry (amplitude δ w ρ)) := by
  by_cases hρ : ρ ∈ Ioo 0 δ
  · let f := fun x : ℝ × ℝ => ((1:ℝ), x.1, (min δ (max 0 x.2))/ρ)
    have hf : Continuous f := by unfold f; fun_prop
    have hmem (x : ℝ × ℝ) : f x ∈ box (2*(δ/ρ)) := by
      have h₁ := div_nonneg (le_min hδ.le (le_max_left (0:ℝ) x.2)) hρ.1.le
      have h₂ := div_le_div_of_nonneg_right (min_le_left δ (max 0 x.2)) hρ.1.le
      exact ⟨⟨zero_le_one,le_rfl⟩,mem_univ _,h₁,by unfold f; dsimp only; linarith⟩
    have hc := (h ρ hρ).1.comp_continuous hf hmem
    let g := fun x : ℝ × ℝ => w ρ 1 x.1 (min δ (max 0 x.2) / ρ) / ρ
    have hg : Measurable g := hc.measurable.div_const ρ
    have he : Function.uncurry (amplitude δ w ρ) =
        fun x : ℝ × ℝ => if x.2 ∈ Ioc 0 δ then g x else 0 := by
      funext x
      by_cases hx : x.2 ∈ Ioc 0 δ
      · simp [Function.uncurry,amplitude,hρ,hx,g,max_eq_right hx.1.le,min_eq_right hx.2]
      · simp [Function.uncurry,amplitude,hx]
    rw [he]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) hg measurable_const
  · have he : Function.uncurry (amplitude δ w ρ) = fun _ => 0 := by
      funext x
      simp [Function.uncurry,amplitude,hρ]
    rw [he]
    exact measurable_const

end SingleControl.Pulse.Cylinder
