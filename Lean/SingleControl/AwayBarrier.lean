module
public import SingleControl.QuadraticPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison away from the inlet, including points near the wall -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {χ w u : Plane → ℝ}

theorem lap_scale (a : ℝ) (h : ContDiff ℝ ∞ u) (x : Plane) :
    planarLap (a • u) x = a * planarLap u x := by
  have h₁ : fderiv ℝ (a • u) = a • fderiv ℝ u :=
    funext fun y => fderiv_const_smul (h.differentiable (by simp) y) a
  have h₂ := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [planarLap,h₁,fderiv_const_smul h₂,smul_apply,smul_eq_mul,mul_add]

theorem lap_continuous (h : ContDiff ℝ ∞ u) : Continuous (planarLap u) := by
  have hc := ((h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  exact ((hc.clm_apply continuous_const).clm_apply continuous_const).add
    ((hc.clm_apply continuous_const).clm_apply continuous_const)

theorem compare_away (dom : Domain Ω Γ)
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ x ∈ frontier Ω, w x = 0)
    (hl : ∀ x ∈ Ω, planarLap w x = -1) (hp : ∀ x ∈ Ω, 0 < w x)
    (hu : ContDiff ℝ ∞ u) (hu₀ : ∀ x ∈ frontier Ω, u x = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ x ∈ frontier Ω, 0 ≤ χ x)
    {M a ε : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hε : 0 < ε)
    (hm : ∀ x ∈ Ω, planarLap χ x ≤ M)
    (hs : ∀ x ∈ Ω, |u x| ≤ a + ε * w x)
    (hf : ∀ x ∈ Ω, χ x < 1 → |planarLap u x| ≤ ε) :
    ∀ x ∈ Ω, χ x = 0 → |u x| ≤ (a*M + 2*ε) * w x := by
  let b := a*M + 2*ε
  let g := a • χ - (-b) • w
  have hg : ContDiff ℝ ∞ g := (hχ.const_smul a).sub (hw.const_smul (-b))
  have he (x) : g x = a * χ x + b * w x := by simp [g]
  have hb (x) (hx : x ∈ frontier Ω) : |u x| ≤ g x := by
    simpa [he x,hu₀ x hx,hw₀ x hx] using mul_nonneg ha (hχ₀ x hx)
  let U := {x | χ x < 1}
  have hs' (x) (hx : x ∈ frontier (Ω ∩ U)) : |u x| ≤ g x := by
    rcases frontier_inter_subset _ _ hx with h|⟨h,h'⟩
    · exact hb x h.1
    by_cases hi : x ∈ Ω
    · have hx' : χ x = 1 := frontier_lt_subset_eq hχ.continuous continuous_const h'
      rw [he,hx',mul_one]
      exact (hs x hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by unfold b; linarith [mul_nonneg ha hM]) (hp x hi).le))
    · exact hb x ⟨h,fun H => hi (interior_subset H)⟩
  have hl' (x) (hx : x ∈ Ω ∩ U) : planarLap g x < -|planarLap u x| := by
    unfold g
    rw [lap_difference (u := a • χ) (q := (-b) • w) (hχ.const_smul a) (hw.const_smul (-b)),lap_scale a hχ,
      lap_scale (-b) hw,hl x hx.1]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (hm x hx.1) ha,hε,hf x hx.1 hx.2]
  intro x hx hz
  have hU : IsOpen U := isOpen_lt hχ.continuous continuous_const
  have h := strict_compare (dom.isOpen.inter hU) (dom.bounded.subset inter_subset_left)
    hg hu hs' hl' x ⟨hx,show χ x < 1 by simp [hz]⟩
  simpa [he x,hz,b] using h

end SingleControl.Reversal
