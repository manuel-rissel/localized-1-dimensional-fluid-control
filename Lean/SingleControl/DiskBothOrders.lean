module
public import SingleControl.DiskTorus
public import ControlFoundations.SmoothCurlSeparation

/-! # Corollary 5.2 in both velocity topologies

Pull the given closed space back to order one. The smooth fields and their
interactions represent the same velocities under the inclusion.
-/

@[expose] public noncomputable section
namespace SingleControl.Disk

section Bounded
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk Passage Moments WallEvolution
open scoped ContDiff

variable {Ω Γ : Set Plane} {p z : Plane} {r ρ : ℝ}
  {C u v : Plane → Plane}

/-- Take the identity for the order-one problem and the velocity embedding
for the energy problem. The interaction rule is imposed in the given
closed space. The conclusion identifies the projected velocity by its curl. -/
theorem corollary_5_2_bounded (dom : Domain Ω Γ)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (j : X Ω →L[ℝ] A)
    {E : Submodule ℝ A} (hE : IsClosed (E : Set A))
    (hi : ∀ V ∈ valid dom, j (state dom V) ∈ E → j (convection dom V) ∈ E →
      ∀ W ∈ valid dom, j (state dom W) ∈ E → j (interaction dom V W) ∈ E)
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk z (4*ρ) ⊆ Ω)
    (hC : Supported (disk p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ x ∈ disk z (3*ρ), ∃ w : X Ω, j w ∈ E ∧
      ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ (relocate p x C - C))
    (hu : Supported (disk z (ρ-r)) u) (hv : Supported (disk z (ρ-r)) v) :
    ∃ w : X Ω, j w ∈ E ∧ ⇑(curl Ω w) =ᵐ[volume.restrict Ω] mixed u v := by
  have hc : IsClosed (E.comap j.toLinearMap : Set (X Ω)) := hE.preimage j.continuous
  exact wall_pairs (dom := dom) hc hi hr hrρ hz hC hn hs ht hu hv

end Bounded

section Periodic
open Set FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open TorusSobolev (Sobolev)
open PhysicalSobolevLowering (lowerNat_selfConvection)
open LinearizedVorticityOperator (realize_mixed)
open SmoothCurlSeparation (lifted mem_lifted closed_lifted realize_mem_lifted)
open Planar.Interior Planar.TorusCriterion
open TwoDisk (Supported Steady relocate)
open LocalTorusForcing (toTorus)
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- Restricting the interaction rule to the stronger topology leaves its
smooth inputs, its quadratic premise and its conclusion unchanged. -/
theorem mixed_lift (hm : m ≤ 1) (he : ScalarForcing.MixedClosure (m := m) E) :
    ScalarForcing.MixedClosure (m := 1) (lifted E hm) := by
  intro u v hu hv hb hu' hv'
  rw [mem_lifted,lowerNat_selfConvection] at hb
  rw [realize_mem_lifted] at hu' hv'
  rw [← realize_mixed,realize_mem_lifted,realize_mixed]
  exact he u v hu hv hb hu' hv'

local notation "P" => (ℝ × ℝ)
local notation "𝔻" => Planar.Interior.Shifts.disk
variable {O : Set P} {C : P → P} {p z : P} {r ρ : ℝ} {U V : SmoothField}

theorem corollary_5_2_torus (ho : Flat O) (hm : m ≤ 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (he : ScalarForcing.MixedClosure (m := m) E)
    (hr : 0 < r) (hrρ : r < ρ) (hz : 𝔻 z (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ y ∈ 𝔻 z (3*ρ), ∃ W : SmoothField,
      Represents O (relocate p y C - C) W ∧ realize m W ∈ E)
    (hu : U ∈ solenoidalFields) (hv : V ∈ solenoidalFields)
    (hU : supportedIn U (toTorus '' 𝔻 z (ρ-r))) (hV : supportedIn V (toTorus '' 𝔻 z (ρ-r))) :
    realize m (LinearizedVorticityOperator.mixed U V) ∈ E := by
  apply (realize_mem_lifted (A := E) hm _).mp
  refine torus_pairs ho (closed_lifted hc hm) (mixed_lift hm he)
    hr hrρ hz hC hn hs ?_ hu hv hU hV
  intro y hy
  obtain ⟨W,hw,hmw⟩ := ht y hy
  exact ⟨W,hw,(realize_mem_lifted hm W).mpr hmw⟩

end Periodic
end SingleControl.Disk
