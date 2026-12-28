module
public import SingleControl.FrontWallTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The initial time of a comparison tube -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m a d F : Plane → ℝ} {Y : Extension.Flow K m} {ε : ℝ}

theorem Tests.initial_radius (ht : Tests Ω Y a d F ε)
    (dom : Domain Ω Γ) (ha : Continuous a) (hd : ContDiff ℝ ∞ d)
    (hi : ∀ x ∈ Ω, 0 < d x) (hε : 0 < ε) :
    ∃ θ > 0, ∀ σ ∈ Ioo 0 θ, ∀ v : Plane, ‖v‖ < θ →
      ∀ x ∈ Ω, ∀ s ∈ Icc (0:ℝ) 1,
      nearby Y x s 0 σ v ∈ Ω → |front a d profile (P s) σ x| < ε := by
  let R := fun p : Slot => rate Y d p.2.1 p.2.2.1 0 p.1.2.1 p.1.2.2
  have hr : Continuous R := rate_cont Y hd (by fun_prop) (by fun_prop) continuous_const
    (by fun_prop) (by fun_prop)
  let G := fun p : Slot => |factor a d p.2.1 * profile p.2.2.2|
  have hg : Continuous G := (((factor_cont ha hd).comp (by fun_prop)).mul
    (profile_continuous.comp (by fun_prop))).abs
  let U := {p : Slot | d p.2.1 ≠ p.1.1 * (P p.2.2.1 - p.2.2.2)} ∪
    ({p : Slot | P p.2.2.1 + R p < p.2.2.2} ∪ {p | G p < ε})
  have ho : IsOpen U := (isOpen_ne_fun (hd.continuous.comp (by fun_prop))
    (Continuous.mul (by fun_prop) ((P_continuous.comp (by fun_prop)).sub (by fun_prop)))).union
    ((isOpen_lt ((P_continuous.comp (by fun_prop)).add hr) (by fun_prop)).union
      (isOpen_lt hg continuous_const))
  have h₀ : ∀ x ∈ closure Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (0,x,s,t) ∈ U := by
    intro x hx s hs t ht'
    by_cases h : x ∈ Ω
    · exact Or.inl (show d x ≠ 0 * (P s - t) by simpa using (hi _ h).ne')
    have hw : x ∈ frontier Ω := ⟨hx,fun hh => h (interior_subset hh)⟩
    rcases lt_or_ge (P s + rate Y d x s 0 0 0) t with H|H
    · exact Or.inr (Or.inl H)
    exact Or.inr (Or.inr (ht.initial x hw s hs t ht' H))
  obtain ⟨θ,hθ,h⟩ := slot_radius dom ho h₀
  refine ⟨θ,hθ,?_⟩
  intro σ hσ v hv x hx s hs hy
  let z := phase d (P s) σ x
  have hp := hσ.1
  by_cases hz : z ∈ Icc (0:ℝ) 1
  · obtain ⟨r,hr',he⟩ := rate_slope Y hd x s 0 v hp
    have he' : d x = σ * (P s - z) := by unfold z phase; field_simp; ring
    have hpos := hi _ hy
    have hh : z ≤ P s + rate Y d x s 0 r v := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    exact ((h σ hσ r hr' v hv x hx s hs z hz).resolve_left
      (fun hn => hn he')).resolve_left (not_lt.mpr hh)
  have hz' : profile z = 0 := by
    rcases lt_or_ge z 0 with h|h
    · exact profile_left h.le
    exact profile_right (le_of_not_ge fun h' => hz ⟨h,h'⟩)
  rw [front,hz',mul_zero,abs_zero]
  exact hε

end SingleControl.Reversal
