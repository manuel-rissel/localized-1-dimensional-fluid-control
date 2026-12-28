module

public import Boundary.AtlasGraph
public import Boundary.AtlasJet
public import Boundary.AtlasSolution
public import Boundary.Change
public import Boundary.GraphBoundary
public import PDE.Elliptic.Regularity.Global.Poisson

/-!
# Global second derivatives of the stream function

Solve the Euclidean problem with load minus the given curl. The Dirichlet
form in PDEAtlas uses the positive operator −Δ. The variational identity
identifies its gradient with our original variational solution in product
coordinates. The change of coordinates for the second-derivative tests
then gives the missing first derivatives of that gradient.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev Topology

variable {Ω Γ : Set Plane}

theorem h2_of_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : ∀ z ∈ frontier Ω, ∃ ρ : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧
      ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) : H2Regularity Ω := by
  intro w ψ G hw
  have op := region_open ho
  have bd := region_bounded hb
  have hg : SobolevSpace.Boundary.HasContDiffGraphBoundary 2 (region Ω) :=
    graphBoundary_of_smooth hs
  obtain ⟨u,hu⟩ := atlas_solution op bd (euclidLoad ho w)
  obtain ⟨U,he,_⟩ := (BoundaryRegularity.dirichletForm_eq_load_iff_h2 op bd hg u _).mp hu
  have eq : G = pull ho (∇ (u : H¹(region Ω))) :=
    pull_unique ho hw _ (atlas_test hu) (atlas_graph op u)
  obtain ⟨D,hD⟩ := atlas_jet op U u he
  rw [eq]
  exact pull_jet ho _ D hD

theorem elliptic_of_gradients (h : Domain Ω Γ)
    (hg : ∀ u : X Ω, curl Ω u = 0 → GradientLimit Ω (val Ω u)) : Elliptic Ω :=
  elliptic_of_regular h.isOpen h.bounded hg (h2_of_smooth h.isOpen h.bounded h.smooth)

end LocalizedBoundary.Spatial
