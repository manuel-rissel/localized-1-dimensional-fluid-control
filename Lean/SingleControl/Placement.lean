module
public import SingleControl.ArcChoice
public import SingleControl.DensityChoice
public import SingleControl.MainTheorem

/-! # Choosing both spatial profiles before any fluid data -/

@[expose] public noncomputable section
namespace SingleControl
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

/-- Existence form of the main theorem. The geometric inputs are the
domain with accessible wall and a nonempty open interior control region. -/
theorem localized_profiles {Ω Γ ω₀ : Set Plane} (dom : Domain Ω Γ)
    (ho : IsOpen ω₀) (hn : ω₀.Nonempty) (hsub : ω₀ ⊆ Ω) :
    ∃ (z : Plane) (a : ℝ) (ha : 0 < a), Interior.ClosedDisk z (3*a) ⊆ ω₀ ∧
    ∃ (c : Arcs Ω Γ) (p : Densities c), p = Wall.standardDensities c ∧
    ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x : H Ω, Interior.Orthogonal Ω x → ∀ F : ℝ → H Ω,
    MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ v : X Ω, ∀ k : ℕ, 1 ≤ k → ∀ G : X Ω → EuclideanSpace ℝ (Fin k),
    ∀ U ∈ 𝓝 v, ((∃ L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), EqOn G L U) ∨
      (ContDiffOn ℝ 1 G U ∧ Function.Surjective (fderiv ℝ G v))) →
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  obtain ⟨z, a, ha, hw⟩ := Interior.choose_scale ho hn
  obtain ⟨c⟩ := Wall.choose_arcs dom
  refine ⟨z, a, ha, hw, c, Wall.standardDensities c, rfl, ?_⟩
  intro ν T b ε ζ hν hb ht hε hζ x hx F hF v k hk G U hU hG
  exact main_theorem dom _ hsub ha hw hν hb ht hε hζ hx hF v hk G hU hG

end SingleControl
