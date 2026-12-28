module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Pairing
public import Planar.TorusRotation.Interaction

/-! # The shrinking lens argument in a flat torus chart

Separate the realized projected mixed term by H¹ functionals, unwrap each
functional to a locally integrable planar density and apply the geometric
pairing argument to that density.
-/

@[expose] public noncomputable section
namespace Planar.Overlap

open Set MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open Planar.Interior Planar.TorusCriterion
open Planar.Interior.TwoDisk (Supported relocate)
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open LocalTorusForcing (toTorus)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1300000
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed

variable {O : Set Plane} {A : Submodule ℝ H1}
  {s r ρ : ℝ} {p z : Plane} {U V : SmoothField} {u v : Plane → Plane}

theorem torus_interactions (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ)
    (hp : 𝔻 p r ⊆ O) (hz : 𝔻 z (4*ρ) ⊆ O)
    (hd : Disjoint (tsupport (vortex s p)) (𝔻 z (4*ρ)))
    (ht : ∀ x ∈ 𝔻 z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ chartSpace O A)
    (hu : Supported (𝔻 z (ρ-r)) u) (hv : Supported (𝔻 z (ρ-r)) v)
    (hU : Represents O u U) (hV : Represents O v V) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.subdisk_same (sub_pos.mpr hr)
    (show ρ-r ≤ 4*ρ by linarith)).trans hz
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish A hc _).mpr
  intro φ hφ
  obtain ⟨H,hi,he⟩ := mixed_density ho φ
  rw [hU.unique (ho.rep (hu.mono hD)),hV.unique (ho.rep (hv.mono hD)),he]
  exact geometric_pairing hi (interaction_pairing ho hint hφ he) hs hsr hr hp hz hd ht hu hv

/-- The circular seed and its translated differences yield the mixed
interaction of any two solenoidal fields in the smaller torus disk. -/
theorem torus_geometric (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ)
    (hp : 𝔻 p r ⊆ O) (hz : 𝔻 z (4*ρ) ⊆ O)
    (hd : Disjoint (tsupport (vortex s p)) (𝔻 z (4*ρ)))
    (ht : ∀ x ∈ 𝔻 z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ chartSpace O A)
    (hu : U ∈ solenoidalFields) (hv : V ∈ solenoidalFields)
    (hU : supportedIn U (toTorus '' 𝔻 z (ρ-r))) (hV : supportedIn V (toTorus '' 𝔻 z (ρ-r))) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.closure_disk_small (sub_pos.mpr hr)
    (show ρ-r < 4*ρ by linarith)).trans hz
  obtain ⟨u,h₁,h₂⟩ := ho.unwrap (sub_pos.mpr hr) hD hu hU
  obtain ⟨v,h₃,h₄⟩ := ho.unwrap (sub_pos.mpr hr) hD hv hV
  exact torus_interactions ho hc hint hs hsr hr hp hz hd ht h₁ h₃ h₂ h₄

end Planar.Overlap
