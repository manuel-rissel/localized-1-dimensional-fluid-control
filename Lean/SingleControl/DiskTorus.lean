module
public import SingleControl.DiskBounded
public import SingleControl.Periodic
public import Planar.Dependency.UnitControl

/-! # The two-disk criterion in a flat chart of the torus -/

@[expose] public noncomputable section
namespace SingleControl.Disk
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open ControlFoundations.PhysicalObservations (strong representativeField)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000
open Planar.Interior Planar.TorusCriterion Planar.Dependency
open TwoDisk (Supported Steady relocate)
open LocalTorusForcing (toTorus)
local notation "P" => (ℝ × ℝ)
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed
variable {O : Set P} {u v C : P → P} {p z : P}
variable {A : Submodule ℝ H1} {U V : SmoothField}
variable {r b ρ R L : ℝ} {m n : ℂ} {F M : P → P} {κ η : ℝ}

theorem chart_pairs (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A) (hr : 0 < r) (hrρ : r < ρ)
    (hz : 𝔻 z (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ y ∈ 𝔻 z (3*ρ), relocate p y C - C ∈ chartSpace O A)
    (hu : Supported (𝔻 z (ρ-r)) u) (hv : Supported (𝔻 z (ρ-r)) v)
    (hU : Represents O u U) (hV : Represents O v V) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.subdisk_same (sub_pos.mpr hrρ)
    (show ρ-r ≤ 4*ρ by linarith)).trans hz
  apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish A hc _).mpr
  intro φ hφ
  obtain ⟨H,hi,he⟩ := mixed_density ho φ
  obtain ⟨k,hk,hkc,hkn,hkb,hpair⟩ := pairs
    («P» := fun f => (∫ x, H x * f x) = 0) (interaction_pairing ho hint hφ he)
    hr hrρ hz hC hn hs ht
  rw [hU.unique (ho.rep (hu.mono hD)),hV.unique (ho.rep (hv.mono hD)),he]
  obtain ⟨f,hf,hfc,hfs,hf'⟩ := TwoDisk.stream hu.smooth hu.compact hu.sol (sub_pos.mpr hrρ) hu.inside
  obtain ⟨g,hg,hgc,hgs,hg'⟩ := TwoDisk.stream hv.smooth hv.compact hv.sol (sub_pos.mpr hrρ) hv.inside
  rw [← hf',← hg',TwoDisk.mixed_fields]
  exact TwoDisk.local_pairing hi hr hrρ hk hkc hkn hkb hpair hf hfc hfs hg hgc hgs

/-- Corollary 5.2 for all solenoidal velocity pairs supported in the smaller
torus disk. Its conclusion concerns the actual projected mixed term. -/
theorem torus_pairs (ho : Flat O) (hc : IsClosed (A : Set H1))
    (hint : ScalarForcing.MixedClosure (m := 1) A) (hr : 0 < r) (hrρ : r < ρ)
    (hz : 𝔻 z (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p r) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ y ∈ 𝔻 z (3*ρ), relocate p y C - C ∈ chartSpace O A)
    (hu : U ∈ solenoidalFields) (hv : V ∈ solenoidalFields)
    (hU : supportedIn U (toTorus '' 𝔻 z (ρ-r))) (hV : supportedIn V (toTorus '' 𝔻 z (ρ-r))) :
    realize 1 (ℒ U V) ∈ A := by
  have hD := (TwoDisk.closure_disk_small (sub_pos.mpr hrρ)
    (show ρ-r < 4*ρ by linarith)).trans hz
  obtain ⟨u,hu',he⟩ := ho.unwrap (sub_pos.mpr hrρ) hD hu hU
  obtain ⟨v,hv',he'⟩ := ho.unwrap (sub_pos.mpr hrρ) hD hv hV
  exact chart_pairs ho hc hint hr hrρ hz hC hn hs ht hu' hv' he he'

/-- Local saturation given the differences of the quarter-radius seed. -/
theorem torus_criterion (ho : Flat O) (hu : Supported O u)
    {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hw : wrap hu ∈ H) (hρ : 0 < ρ) (hD : 𝔻 p (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p ρ) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ E : Submodule ℝ (P → P), TwoDisk.Rotates O E → u ∈ E →
      ∀ y ∈ 𝔻 p (3*ρ), relocate p y C - C ∈ E) : LocallySaturating H := by
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hrot := chart_rotates ho hc hr
  have hint := mixed_of_returns hc hr (generated_mean hH)
  have hmem := (ho.rep hu).mem.mpr (show realize 1 (wrap hu) ∈ generated H from hle hw)
  obtain ⟨r,hr',hb,h⟩ := TwoDisk.shrink hρ hC.compact hC.inside
  have hv : Supported (𝔻 p r) C := {hC with inside := h}
  let d := min (ρ-r) (1/4)
  have hd' : 0 < d := lt_min (sub_pos.mpr hb) (by norm_num)
  have hsub := TwoDisk.subdisk_same (c := p) hd' (min_le_left _ _)
  refine ⟨p,d,hd',by linarith [show d ≤ 1/4 from min_le_right _ _],?_⟩
  intro U hU hUS
  have hV : supportedIn U (toTorus '' 𝔻 p (ρ-r)) := hUS.trans (image_mono hsub)
  have he := torus_pairs ho hc hint hr' hb hD hv hn hs (ht _ hrot hmem) hU hU hV hV
  rw [B,map_smul]
  exact (generated H).smul_mem _ he

theorem torus_control (ho : Flat O) (hu : Supported O u)
    (hρ : 0 < ρ) (hD : 𝔻 p (4*ρ) ⊆ O)
    (hC : Supported (𝔻 p ρ) C) (hn : C ≠ 0) (hs : Steady C)
    (ht : ∀ E : Submodule ℝ (P → P), TwoDisk.Rotates O E → u ∈ E →
      ∀ y ∈ 𝔻 p (3*ρ), relocate p y C - C ∈ E) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
    SingleControl.Periodic.Controls (representativeField (wrap hu)) := by
  have hH := phase_span (g := fun _ : Unit => wrap hu)
    (fun _ => wrap_sol hu) (fun _ => wrap_mean hu)
  have hs' := torus_criterion ho hu hH (Submodule.subset_span ⟨(),rfl⟩) hρ hD hC hn hs ht
  have hw := periodic_control_of_saturation _ (fun _ : Unit => wrap_sol hu) (fun _ => wrap_mean hu) hs'
  refine ⟨hs',SingleControl.Periodic.controls_of_windows ?_
    (Planar.FiniteControls.mean_representative (wrap_mean hu)) (scalar_control hw).windows⟩
  rw [Registry.IsSmooth,PhysicalObservations.lift_representativeField]
  exact PeriodGeometry.smooth _

/-- Theorem 5.3, torus in unit-cell coordinates. The second conclusion
uses the physical period rescaling for the controlled equation. -/
theorem theorem_5_3_ii (ho : Flat O) (h : ClosedArrangement O m n b R L κ η F M C) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap h.whole)) ∧
    SingleControl.Periodic.Controls (representativeField (wrap h.whole)) := by
  obtain ⟨_,_,g⟩ := h.toArrangement
  exact torus_control ho h.whole (by linarith [h.geo.radius] : 0 < R/4) g.chart g.small
    g.nonzero g.third (fun _ => g.translations)

theorem remark_5_4_ii (ho : Flat O) (h : ClosedArrangement O m n b R L κ η F M C)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (h.scale hs).whole)) ∧
    SingleControl.Periodic.Controls (representativeField (wrap (h.scale hs).whole)) :=
  theorem_5_3_ii ho (h.scale hs)

theorem shifted_torus {D : ℝ} (ho : Flat (𝔻 z D))
    (h : ClosedArrangement (𝔻 0 D) m n b R L κ η F M C)
    (hu : Supported (𝔻 z D) (moveChart z (F+M+C))) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap hu)) ∧
    SingleControl.Periodic.Controls (representativeField (wrap hu)) := by
  obtain ⟨_,_,g⟩ := h.toArrangement
  exact torus_control ho hu (by linarith [h.geo.radius] : 0 < R/4)
    (move_disk (z := z) g.chart Subset.rfl) (move_inside g.small z)
    (move_ne_zero g.nonzero z) (move_steady g.third z)
    (fun _ => g.shifted (z := z) Subset.rfl)

end SingleControl.Disk
