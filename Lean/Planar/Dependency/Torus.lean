module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.UnitControl
public import Planar.Dependency.Differences
public import Planar.Dependency.Setup
public import Planar.TorusRotation.Control
public import Planar.Periodic.Target

/-!
# The three-vortex construction in an arbitrary flat chart of the torus

The rotation rule is conjugated only in a planar chart. Periodization
and the physical 2π rescaling use the same fixed profile for all data.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open ControlFoundations.PhysicalObservations (strong representativeField)
open Planar.Interior
local notation "𝔻" => Planar.Interior.Shifts.disk
open Planar.TorusCriterion
open LocalTorusForcing (toTorus)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1700000
local notation "P" => (ℝ × ℝ)
local notation "χ" => Complex.equivRealProdCLM

variable {z : P} {F M C : P → P} {a b R L κ η D : ℝ} {m n : ℂ}

private theorem translated_saturation (ho : Flat (𝔻 z D))
    (h : TwoDisk.Setup (𝔻 0 D) m n b R L κ η F M C)
    (hu : TwoDisk.Supported (𝔻 z D) (moveChart z (F+M+C)))
    {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hw : wrap hu ∈ H) : LocallySaturating H := by
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hrot := chart_rotates ho hc hr
  have hint := mixed_of_returns hc hr (generated_mean hH)
  have hmem := (ho.rep hu).mem.mpr (show realize 1 (wrap hu) ∈ generated H from hle hw)
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h (z := z) Subset.rfl hrot hmem
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  have hC := move_inside h.small z
  obtain ⟨r,hr',hb,hs⟩ := TwoDisk.shrink hρ hC.compact hC.inside
  have hB : 𝔻 (z+χ n) r ⊆ 𝔻 z D := move_disk
    ((TwoDisk.subdisk_same hr' (show r ≤ b by linarith [h.geo.bound])).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) Subset.rfl
  have hv : TwoDisk.Supported (𝔻 (z+χ n) r) (moveChart z C) := {hC with inside := hs}
  let d := min (R/8-r) (1/4)
  have hd' : 0 < d := lt_min (sub_pos.mpr hb) (by norm_num)
  have hsub := TwoDisk.subdisk_same (c := y) hd' (min_le_left _ _)
  refine ⟨y,d,hd',by linarith [show d ≤ 1/4 from min_le_right _ _],?_⟩
  intro U hU hUS
  have hV : supportedIn U (toTorus '' 𝔻 y (R/8-r)) := hUS.trans (image_mono hsub)
  have he := mixed_local_interactions ho hc hint hr' hb hB hD hv (move_ne_zero h.nonzero z)
    (move_steady h.third z) hd ht hU hU hV hV
  rw [B,map_smul]
  exact (generated H).smul_mem _ he

/-- Application of the periodic two-disk criterion at an arbitrary chart location. -/
theorem periodic_profile_saturation (z : P) (ha : 0 < a) (hs : 10*a < 1) :
    LocallySaturating (spanFamily (fun _ : Unit => ScalarForcing.repeated z ha 0)) := by
  have h := cell_setup ha
  obtain ⟨ho,hi,_⟩ := cell_chart z ha hs
  have hflat : Flat (𝔻 z (3*a)) := ⟨ho,hi⟩
  by_cases hz : z = 0
  · subst z
    have he : wrap h.whole = ScalarForcing.repeated 0 ha 0 := by
      apply Subtype.ext
      have h0 : TranslatedInteractions.translate (0:P) (cell a) = cell a :=
        funext fun x => by simp [TranslatedInteractions.translate]
      have hp := (repeated_cell (0:P) ha).symm
      rw [h0] at hp
      exact hp
    rw [← he]
    exact (periodic_two_disk_control hflat h).1
  have hu : TwoDisk.Supported (𝔻 z (3*a)) (moveChart z (cell a)) := by
    simpa only [add_zero,cell] using move_inside h.whole z
  have he : wrap hu = ScalarForcing.repeated z ha 0 := Subtype.ext (repeated_cell z ha).symm
  rw [← he]
  have hH := phase_span (g := fun _ : Unit => wrap hu)
    (fun _ => wrap_sol hu) (fun _ => wrap_mean hu)
  exact translated_saturation hflat h hu hH (Submodule.subset_span ⟨(),rfl⟩)

/-- Theorem 2.3 via the periodic two-disk criterion and Theorem 4.2
for the prescribed periodic profile and all orders of physical observations. -/
theorem theorem_2_3_by_criteria {region : Set Registry.Torus}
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

end Planar.Dependency
