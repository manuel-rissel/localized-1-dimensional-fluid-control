module
public import SingleControl.Endpoint

/-! # The physical boundary statement with an explicit uniform primitive bound -/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {T b ζ : ℝ} {α : ℝ → ℝ}

theorem Admissible.sup_lt (ha : Admissible T b ζ α) (hT : 0 ≤ T) :
    sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ := by
  obtain ⟨r,hr,h⟩ := ha.uniform hT
  exact lt_of_le_of_lt (csSup_le ((nonempty_Icc.mpr hT).image _)
    (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)) hr

theorem Controls.explicit {p : Densities c} (hc : Controls p p.u)
    {ν ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) {k : ℕ} (hk : 1 ≤ k)
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω) :
    ∃ (α : ℝ → ℝ) (u : Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨y,⟨α,ha,u,h₀,h₁⟩,he,hL⟩ := hc ν T b ε ζ hν hb ht hε hζ x hx F hF k hk L v
  exact ⟨α,u,y,ha.smooth,ha.compact,ha.support,ha.zero,ha.sup_lt (hb.trans ht.le),
    h₀,h₁,he,hL⟩

end SingleControl.Wall
