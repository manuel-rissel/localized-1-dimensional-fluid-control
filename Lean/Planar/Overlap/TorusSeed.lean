module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Torus
public import Planar.Dependency.UnitControl
public import Planar.Overlap.Seed
public import Planar.TorusRotation.Control

/-! # The periodic profile (2.1) via the circular-seed argument

In the unit chart the seed has radius a/1000. Fix the enclosing disk
at radius a/320, strictly inside the available radius (a/20)/8.
The same construction works at every translated chart centre.
-/

@[expose] public noncomputable section
namespace Planar.Overlap

open Set FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open ControlFoundations.PhysicalObservations (strong)
open Planar.Interior Planar.Dependency Planar.TorusCriterion
open LocalTorusForcing (toTorus)
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "χ" => Complex.equivRealProdCLM
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1700000

variable {a : ℝ} {z : Plane}

/-- The geometric overlap proof gives local saturation for every admissible
space containing the periodized physical cell. -/
theorem saturation_of_cell (ha : 0 < a) (hs : 10*a < 1) (ho : Flat (𝔻 z (3*a)))
    (hu : TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)))
    {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hw : wrap hu ∈ H) : LocallySaturating H := by
  have h := cell_setup ha
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hrot := chart_rotates ho hc hr
  have hint := mixed_of_returns hc hr (generated_mean hH)
  have hmem := (ho.rep hu).mem.mpr (show realize 1 (wrap hu) ∈ generated H from hle hw)
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h (z := z) Subset.rfl hrot hmem
  rw [Dependency.translated_seed] at hd ht
  have hsr : a/1000 < a/320 := by linarith
  have hρ : a/320 < a/20/8 := by linarith
  have hp : 𝔻 (z+χ (Centres.p a)) (a/320) ⊆ 𝔻 z (3*a) := move_disk
    ((TwoDisk.subdisk_same (by positivity : 0 < a/320) (show a/320 ≤ a/8 by linarith)).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) Subset.rfl
  refine ⟨y,a/20/8-a/320,sub_pos.mpr hρ,by linarith,?_⟩
  intro U hU hUS
  have hV : supportedIn U (toTorus '' 𝔻 y (a/20/8-a/320)) := hUS
  have he := torus_geometric ho hc hint (by positivity : 0 < a/1000) hsr hρ hp hD hd ht
    hU hU hV hV
  rw [B,map_smul]
  exact (generated H).smul_mem _ he

theorem periodic_profile_saturation (z : Plane) (ha : 0 < a) (hs : 10*a < 1) :
    LocallySaturating (spanFamily (fun _ : Unit => ScalarForcing.repeated z ha 0)) := by
  obtain ⟨ho,hi,_⟩ := cell_chart z ha hs
  have hu : TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)) := by
    simpa only [add_zero,cell] using move_inside (cell_setup ha).whole z
  have he : wrap hu = ScalarForcing.repeated z ha 0 := Subtype.ext (repeated_cell z ha).symm
  rw [← he]
  have hH := phase_span (g := fun _ : Unit => wrap hu)
    (fun _ => wrap_sol hu) (fun _ => wrap_mean hu)
  exact saturation_of_cell ha hs ⟨ho,hi⟩ hu hH (Submodule.subset_span ⟨(),rfl⟩)

/-- Theorem 2.3 via the shrinking lens argument, on the prescribed profile with the physical
scaling and all orders of observations. -/
theorem theorem_2_3_by_overlap {region : Set Registry.Torus}
    (hregion : IsOpen region) (hne : region.Nonempty) : Periodic.Target region := by
  let σ := PeriodGeometry.torusScale Registry.period_pos
  have hopen : IsOpen (σ ⁻¹' region) := hregion.preimage σ.continuous
  have hn : (σ ⁻¹' region).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p, by simpa only [mem_preimage, σ.apply_symm_apply] using hp⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  have hu : TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)) := by
    simpa only [add_zero,cell] using move_inside (cell_setup ha).whole z
  have he : wrap hu = ScalarForcing.repeated z ha 0 := Subtype.ext (repeated_cell z ha).symm
  have hh := periodic_profile_saturation z ha hs
  rw [← he] at hh
  refine ⟨ScalarForcing.field z ha,ScalarForcing.profile z ha hs hl,scalar_control ?_⟩
  rw [ScalarForcing.field,← he]
  exact periodic_control_of_saturation _ (fun _ => wrap_sol hu) (fun _ => wrap_mean hu) hh

end Planar.Overlap
