module
public import SingleControl.SeparateDirichlet
public import SingleControl.SeparateCollar

/-! # Identification with the physical harmonic fields and Lie bracket -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Bracket

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {I : Set ℝ}
    (dom : Domain Ω Γ) (p : Densities c)

/-- The stream of a level field has the same boundary normalization
as the weighted lift of the corresponding unweighted packet. -/
theorem weighted_lift (q : Level I) :
    (q.lift dom p).Harmonic Ω ∧
    (∀ s ∈ Ioo 0 c.L, streams dom p q (c.ξ s) = p.u s ^ 2 * q.signal p s) ∧
    ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → streams dom p q x = 0 := by
  obtain ⟨hh,hv,ho⟩ := q.lift_spec dom p
  exact ⟨hh,fun s hs => (hv s hs).trans (q.weighted p s),ho⟩

def Z (q : Level I) : Plane → Plane := -Extension.field (streams dom p q)

theorem physical_single (q : Level I) (x : Plane) :
    Probe.field (streams dom p) (.single q) x = vector (Z dom p q x) := by
  change -Jgrad (streams dom p q) x = vector (-Extension.field (streams dom p q) x)
  rw [Jgrad_eq]
  ext i
  fin_cases i <;> simp [vector]

/-- Both minus signs are included before forming the commutator. -/
theorem physical_bracket (q r : Level I) (hd : Disjoint (tsupport q.q) (tsupport r.q))
    (x : Plane) :
    Probe.field (streams dom p) (.bracket q r hd) x =
      vector (Bracket.commutator (Z dom p q) (Z dom p r) x) := by
  have he := negative_bracket (q.lift dom p).smooth (r.lift dom p).smooth x
  exact (Jgrad_eq (physicalPoisson (streams dom p q) (streams dom p r)) x).trans
    (congrArg vector he.symm)

end SingleControl.Separate
