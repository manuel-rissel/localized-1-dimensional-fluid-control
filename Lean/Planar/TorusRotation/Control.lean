module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Interaction
public import Planar.TorusCriterion.Control
public import Planar.TwoDisk.Generic

/-! # One scalar control under the two-disk criterion on the torus -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Planar.Interior
open Planar.Interior.TwoDisk (Supported Steady Core Separates rotate)
open PhysicalStress (divergence)
open GlobalVectorCalculus (planarCurl)
open LocalTorusForcing (toTorus toTorus_shift toTorus_surjective toTorus_continuous)
open PhysicalMean (quotient quotient_toTorus)
open PeriodicVortices (periodizeVector periodizeVector_shift)
open Periodization (periodize shift Lattice)
open scoped Real ComplexConjugate
local notation "P" => (ℝ × ℝ)
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed
variable {O K : Set P} {u v w : P → P} {f g : P → ℝ} {x p z : P} {α q : ℂ}
variable {A : Submodule ℝ H1} {U V W : SmoothField}
variable {s S t r a b ρ R L : ℝ}

open PhysicalObservations (representativeField)
variable {m n : ℂ} {F M C : P → P} {κ η : ℝ}

/-- Forcing by one profile. The construction continues to work if
other smooth, zero-mean directions are added to the control space. -/
theorem saturation_of_disks (ho : Flat O) (h : TwoDisk.Setup O m n b R L κ η F M C)
    {H : Submodule ℝ SmoothField} (hH : H ≤ (strong 1).comap (realize 1))
    (hw : wrap h.whole ∈ H) : LocallySaturating H := by
  obtain ⟨hle,hc,hr⟩ := generated_admissible H
  have hrot := chart_rotates ho hc hr
  have hint := mixed_of_returns hc hr (generated_mean hH)
  have hmem := (ho.rep h.whole).mem.mpr (show realize 1 (wrap h.whole) ∈ generated H from hle hw)
  obtain ⟨z,hz,hd,ht⟩ := h.seed_translation_differences hrot hmem
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  obtain ⟨r,hr',hb,hs⟩ := TwoDisk.shrink hρ h.small.compact h.small.inside
  have hB : 𝔻 (χ n) r ⊆ O :=
    (TwoDisk.subdisk_same hr' (show r ≤ b by linarith [h.geo.bound])).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)
  have hC : Supported (𝔻 (χ n) r) C := {h.small with inside := hs}
  let d := min (R/8-r) (1/4)
  have hd' : 0 < d := lt_min (sub_pos.mpr hb) (by norm_num)
  have hsub := TwoDisk.subdisk_same (c := z) hd' (min_le_left _ _)
  refine ⟨z,d,hd',by linarith [show d ≤ 1/4 from min_le_right _ _],?_⟩
  intro U hU hUS
  have hV : supportedIn U (toTorus '' 𝔻 z (R/8-r)) := hUS.trans (image_mono hsub)
  have he := mixed_local_interactions ho hc hint hr' hb hB (hz.trans h.inside) hC h.nonzero h.third hd ht
    hU hU hV hV
  rw [B,map_smul]
  exact (generated H).smul_mem _ he

/-- The R/8 case of Theorem 5.3 in unit-cell coordinates. The second
conclusion is physical control after the fixed period rescaling. -/
theorem periodic_two_disk_control (ho : Flat O) (h : TwoDisk.Setup O m n b R L κ η F M C) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap h.whole)) ∧
    FiniteControls.Controls (fun _ : Unit => representativeField (wrap h.whole)) := by
  have hH := phase_span (g := fun _ : Unit => wrap h.whole)
    (fun _ => wrap_sol h.whole) (fun _ => wrap_mean h.whole)
  have hs := saturation_of_disks ho h hH (Submodule.subset_span ⟨(),rfl⟩)
  exact ⟨hs,periodic_control_of_saturation _ (fun _ => wrap_sol h.whole) (fun _ => wrap_mean h.whole) hs⟩

/-- Remark 5.4 for this R/8 configuration on the torus. -/
theorem periodic_weighted_control (ho : Flat O) (h : TwoDisk.Setup O m n b R L κ η F M C)
    {s₁ s₂ s₃ : ℝ} (hs : s₁*s₂*s₃ ≠ 0) :
    LocallySaturating (spanFamily (fun _ : Unit => wrap (h.scale hs).whole)) ∧
    FiniteControls.Controls (fun _ : Unit => representativeField (wrap (h.scale hs).whole)) :=
  periodic_two_disk_control ho (h.scale hs)

end Planar.TorusCriterion
