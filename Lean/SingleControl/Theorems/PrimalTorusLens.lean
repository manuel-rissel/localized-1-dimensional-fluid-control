module
public import SingleControl.Theorems.OverlapTorus
public import SingleControl.Theorems.PrimalTorus
import Mathlib.Tactic.Linarith

/-! # Recovering the torus quadratic term from the local overlap stress -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set FlowAnalysis ControlFoundations Counting Planar.TorusCriterion
open Planar.FourierControl (B)
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMeanZeroDensity (lerayField_divergence)
open PhysicalStress (stressDivergence_contDiff mixedStress stressDivergence
  mixedStress_divergence_of_solenoidal)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open TorusSobolev (Sobolev)
open Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk)
open Planar.Overlap (Plane Entry vortex)
open LocalTorusForcing (toTorus)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {O : Set Plane} {s r ρ : ℝ} {p z : Plane}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

private theorem diagonal_support (u : Plane → Plane) (j : Entry) :
    Function.support (mixedStress u u j) ⊆ Function.support u := by
  intro x hx
  by_contra hn
  have h : u x = 0 := not_not.mp hn
  apply hx
  cases j <;> simp [mixedStress,FlowAnalysis.LensRotation.mixedEntry,h]

/-- Every smooth solenoidal field supported on the smaller torus patch
has its projected quadratic term in the prescribed velocity space. -/
theorem quadratic (ho : Flat O) (hm : m ≤ 1)
    (hE : IsClosed (E : Set (Sobolev (m:ℝ)))) (hi : ScalarForcing.MixedClosure (m := m) E)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (ht : ∀ x ∈ disk z (3*ρ), ∃ W : SmoothField,
      Represents O (relocate p x (vortex s p) - vortex s p) W ∧ realize m W ∈ E)
    {U : SmoothField} (hu : U ∈ solenoidalFields)
    (hU : supportedIn U (toTorus '' disk z (ρ-r))) : realize m (B U) ∈ E := by
  have hD := (closure_disk_small (p := z) (sub_pos.mpr hr)
    (show ρ-r < 4*ρ by linarith)).trans hz
  obtain ⟨u,hw,hrep⟩ := ho.unwrap (sub_pos.mpr hr) hD hu hU
  have hd := hw.sol
  have hu' := hw.smooth
  have he : stressDivergence (mixedStress u u) = CoreTransportSobolev.physicalMixed u u :=
    funext fun x => mixedStress_divergence_of_solenoidal
      (hu'.differentiable (by simp) x) (hu'.differentiable (by simp) x) (hd x) (hd x)
  have hem : planarCurl (stressDivergence (mixedStress u u)) = TwoDisk.mixed u u := by
    rw [he]
    exact funext (LinearizedVorticity.planarCurl_physicalMixed_of_solenoidal hu' hu' hd hd)
  have hS := VortexTransport.mixedStress_contDiff hu' hu'
  have hc := fun j => hw.compact.mono (diagonal_support u j)
  have hi' := fun j => (closure_mono (diagonal_support u j)).trans hw.inside
  have hb := hw.mono (subset_closure.trans hD)
  rw [hrep.unique (ho.rep hb),B,map_smul]
  apply E.smul_mem
  apply (periodic_mixed ho hm hb hb).mp
  rw [← hem]
  apply (periodic_member ho hm (lerayField_divergence _) (Overlap.projected_mean hS hc)
    (planarCurl_contDiff (stressDivergence_contDiff hS)) (Overlap.compact_stress hc)
    ((Overlap.stress_support hi').trans (subset_closure.trans hD)) (Overlap.projected_curl hS hc)).mpr
  rw [PhysicalMeanZeroDensity.realize_lerayField]
  exact Overlap.torus ho hm hE hi hs hsr hr hz ht (mixedStress u u) hS hc hi'

end SingleControl.Theorems.PrimalTorus
