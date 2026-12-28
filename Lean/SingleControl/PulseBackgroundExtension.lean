module
public import Planar.WallData.Formula
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the fixed smooth arclength extension -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.ExtensionBounds
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Formula)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {R S : (ℝ → ℝ) → Plane → ℝ} {K L U : ℝ}
  {a : Plane → ℝ}

theorem lift_smooth (h : Formula R) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R f) := by
  induction h with
  | eval hk => exact hf.comp hk
  | plus _ _ ih ig => exact ih.add ig
  | times ha _ ih => exact ha.mul ih

theorem time_smooth (h : Formula R) {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => R (g t))) := by
  induction h with
  | eval hk => exact hg.comp (contDiff_fst.prodMk (hk.comp contDiff_snd))
  | plus _ _ ih ig => exact ih.add ig
  | times ha _ ih => exact (ha.comp contDiff_snd).mul ih

theorem subtract (h : Formula R) (f g : ℝ → ℝ) : R (f-g) = R f - R g := by
  induction h with
  | eval hk => rfl
  | plus _ _ ih ig => simp only [ih,ig]; abel
  | times ha _ ih => simp only [ih,mul_sub]

theorem zero (h : Formula R) : R 0 = 0 := by
  simpa using subtract h 0 0

structure Estimate (Ω : Set Plane) (R : (ℝ → ℝ) → Plane → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  sup : ∀ {M : ℝ}, 0 ≤ M → ∀ f : ℝ → ℝ, (∀ y, ‖f y‖ ≤ M) →
    ∀ x ∈ closure Ω, ‖R f x‖ ≤ K*M
  slope : ∀ {M : ℝ}, 0 ≤ M → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
    (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖deriv f y‖ ≤ M) →
    ∀ x ∈ closure Ω, ‖fderiv ℝ (R f) x‖ ≤ K*M

theorem Estimate.eval (ha : ContDiff ℝ ∞ a)
    (hd : ∀ x ∈ closure Ω, ‖fderiv ℝ a x‖ ≤ K) (hk : 1 ≤ K) :
    Estimate Ω (fun f => f ∘ a) K where
  nonneg := zero_le_one.trans hk
  sup := fun {M} hm f hf x _ => (hf (a x)).trans (le_mul_of_one_le_left hm hk)
  slope := by
    intro M hm f hs _ hf x hx
    rw [fderiv_comp x (hs.differentiable (by simp) _) (ha.differentiable (by simp) _)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm K,← norm_deriv_eq_norm_fderiv]
    exact mul_le_mul (hf (a x)) (hd x hx) (norm_nonneg _) hm

theorem Estimate.plus (hr : Formula R) (hs : Formula S)
    (h : Estimate Ω R K) (g : Estimate Ω S L) :
    Estimate Ω (fun f => R f + S f) (K+L) where
  nonneg := add_nonneg h.nonneg g.nonneg
  sup := by
    intro M hm f hf x hx
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.sup hm f hf x hx) (g.sup hm f hf x hx))
  slope := by
    intro M hm f hd hf hv x hx
    rw [fderiv_add ((lift_smooth hr hd).differentiable (by simp) _)
      ((lift_smooth hs hd).differentiable (by simp) _),add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h.slope hm f hd hf hv x hx) (g.slope hm f hd hf hv x hx))

theorem Estimate.times (hr : Formula R) (ha : ContDiff ℝ ∞ a)
    (h : Estimate Ω R K) (hl : 0 ≤ L) (hu : 0 ≤ U)
    (h₀ : ∀ x ∈ closure Ω, ‖a x‖ ≤ L) (h₁ : ∀ x ∈ closure Ω, ‖fderiv ℝ a x‖ ≤ U) :
    Estimate Ω (fun f => a * R f) ((L+U)*K) where
  nonneg := mul_nonneg (add_nonneg hl hu) h.nonneg
  sup := by
    intro M hm f hf x hx
    rw [Pi.mul_apply,norm_mul,mul_assoc]
    exact mul_le_mul ((h₀ x hx).trans (le_add_of_nonneg_right hu))
      (h.sup hm f hf x hx) (norm_nonneg _) (add_nonneg hl hu)
  slope := by
    intro M hm f hd hf hv x hx
    rw [fderiv_mul (ha.differentiable (by simp) _)
      ((lift_smooth hr hd).differentiable (by simp) _)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_assoc,add_mul,mul_comm U]
    exact add_le_add (mul_le_mul (h₀ x hx) (h.slope hm f hd hf hv x hx) (norm_nonneg _) hl)
      (mul_le_mul (h.sup hm f hf x hx) (h₁ x hx) (norm_nonneg _) (mul_nonneg h.nonneg hm))

theorem estimate (dom : Domain Ω Γ) (h : Formula R) : ∃ K, Estimate Ω R K := by
  have hc := dom.bounded.isCompact_closure
  induction h with
  | @eval k hk =>
    obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn
      (hk.continuous_fderiv (by simp)).continuousOn
    exact ⟨max 1 K,Estimate.eval hk (fun x hx => (hK x hx).trans (le_max_right _ _))
      (le_max_left _ _)⟩
  | plus h g ih ig =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨L,hL⟩ := ig
    exact ⟨K+L,hK.plus h g hL⟩
  | times ha h ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
    obtain ⟨U,hU⟩ := hc.exists_bound_of_continuousOn
      (ha.continuous_fderiv (by simp)).continuousOn
    exact ⟨_,hK.times h ha (abs_nonneg L) (abs_nonneg U)
      (fun x hx => (hL x hx).trans (le_abs_self _))
      (fun x hx => (hU x hx).trans (le_abs_self _))⟩

end SingleControl.ImpulseGeneral.ExtensionBounds
