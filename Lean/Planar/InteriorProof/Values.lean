module

public import Planar.InteriorProof.Point
public import Planar.InteriorProof.WallExtension

/-!
# Admissible fields on an arbitrary open patch

Consequences of Lemma 6.2 stated without auxiliary trace or density
hypotheses. In the midpoint formula both fields can retain the same
finite list of linear measurements as the given one.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Tests
open Set LocalizedBoundary LocalizedBoundary.Spatial
variable {Ω Γ D : Set Plane}

theorem quadratic_range (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) :
    ∃ G : WallGeometry Ω, WallFlux Ω G.γ ∧
      ∀ U : Submodule ℝ (tests dom D), FiniteDimensional ℝ (tests dom D ⧸ U) →
        ∀ y : Fin G.n → ℝ, ∃ v ∈ U, wallQ G.b (τ G v) = y := by
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  let T := τ G (dom := dom) (D := D)
  let M := T.range.topologicalClosure
  let : FiniteDimensional ℝ (WallL2 ⧸ M) := traceRich dom hD hne hsub hG
  refine ⟨G,hG.flux,?_⟩
  intro U hU y
  obtain ⟨v,hv,hq⟩ := wall_range G.b G.mean G.spans (traceForm G.b T) T M.mkQ
    (by rw [Submodule.ker_mkQ]) (traceForm_self G.b T) U y
  exact ⟨v,hv,(traceForm_self G.b T v).symm.trans hq⟩

theorem admissible_at (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) (x : Plane) (hx : x ∈ Ω) (y : Plane) :
    ∃ u : tests dom D, B u u ∈ tests dom D ∧ field u x = y := by
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨u,hu⟩ := allValues dom hD hsub hne x hx y
  obtain ⟨v,hv,he⟩ := prescribed (traceRich dom hD hne hsub hG) hG.flux u hx
  exact ⟨v,hv,he.trans hu⟩

set_option maxHeartbeats 1000000 in
theorem admissible_midpoint (dom : Domain Ω Γ) (hD : IsOpen D) (hsub : D ⊆ Ω)
    (hne : D.Nonempty) {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (P : tests dom D →ₗ[ℝ] Z) (w : tests dom D) :
    ∃ u v : tests dom D, B u u ∈ tests dom D ∧ B v v ∈ tests dom D ∧
      u + v = w + w ∧ P u = P w ∧ P v = P w := by
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  let T := τ G (dom := dom) (D := D)
  let M := T.range.topologicalClosure
  let : FiniteDimensional ℝ (WallL2 ⧸ M) := traceRich dom hD hne hsub hG
  obtain ⟨u,v,hu,hv,he⟩ := split_preserving G.b G.mean G.spans T M.mkQ
    (by rw [Submodule.ker_mkQ]) P w
  have aux (a : tests dom D) (h : wallQ G.b (τ G a) = 0) : B a a ∈ tests dom D := by
    apply (localize _ _).mpr
    intro p
    have hg := green G a hG.flux p
    rw [traceForm_self,h,map_zero] at hg
    exact (mul_eq_zero.mp hg).resolve_left (by norm_num)
  exact ⟨u,v,aux u hu,aux v hv,he⟩

end Planar.Interior.Tests
