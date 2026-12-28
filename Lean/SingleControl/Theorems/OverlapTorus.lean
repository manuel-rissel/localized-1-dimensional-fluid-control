module
public import SingleControl.Theorems.OverlapPeriodic
public import SingleControl.Theorems.OverlapBounded
public import SingleControl.DiskBothOrders
import Mathlib.Tactic.Linarith

/-! # Projected stresses on a periodic chart in orders zero and one -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Overlap
open Set FlowAnalysis ControlFoundations Counting Planar.TorusCriterion
open Planar.FourierControl (realize_B)
open RealSmoothSobolev (SmoothField realize)
open PhysicalMeanZeroDensity (lerayField lerayField_divergence)
open PhysicalStress (stressDivergence_contDiff)
open TorusSobolev (Sobolev projection)
open SmoothCurlSeparation (lifted realize_mem_lifted)
open Planar.Interior.Shifts (disk)
open Planar.Interior.TwoDisk (relocate subdisk_same)
open Planar.Overlap (Plane Entry vortex)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {O : Set Plane} {s r ρ : ℝ} {p z : Plane}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- Every smooth symmetric stress supported in the smaller disk gives a
velocity in the prescribed subspace. The projection is the Fourier Leray
projector of the periodized stress divergence, including its zero mode. -/
theorem torus (ho : Flat O) (hm : m ≤ 1)
    (hE : IsClosed (E : Set (Sobolev (m:ℝ)))) (hi : ScalarForcing.MixedClosure (m := m) E)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (ht : ∀ x ∈ disk z (3*ρ), ∃ W : SmoothField,
      Represents O (relocate p x (vortex s p) - vortex s p) W ∧ realize m W ∈ E)
    (S : Entry → Plane → ℝ) (hS : ∀ i, ContDiff ℝ ∞ (S i))
    (hc : ∀ i, HasCompactSupport (S i)) (he : ∀ i, tsupport (S i) ⊆ disk z (ρ-r)) :
    projection (m:ℝ) (realize m (periodicDivergence hS hc)) ∈ E := by
  rw [← PhysicalMeanZeroDensity.realize_lerayField]
  have hD := (subdisk_same (c := z) (sub_pos.mpr hr)
    (by linarith : ρ-r ≤ 4*ρ)).trans hz
  have ht' : ∀ x ∈ disk z (3*ρ),
      relocate p x (vortex s p) - vortex s p ∈ chartSpace O (lifted E hm) := by
    intro x hx
    obtain ⟨W,hW,h⟩ := ht x hx
    exact hW.mem.mpr ((realize_mem_lifted hm W).mpr h)
  apply (periodic_member ho hm (lerayField_divergence _) (projected_mean hS hc)
    (GlobalVectorCalculus.planarCurl_contDiff (stressDivergence_contDiff hS))
    (compact_stress hc) ((stress_support he).trans hD) (projected_curl hS hc)).mp
  refine stress ho.isOpen (TorusStress.closed_admissible ho hm hE)
    ?_ hs hsr hr hz ht' S hS hc he
  intro u v hu hv hq h₁ h₂
  apply (periodic_mixed ho hm hu hv).mpr
  apply (realize_mem_lifted (A := E) hm _).mp
  rw [LinearizedVorticityOperator.realize_mixed]
  apply Disk.mixed_lift hm hi _ _ (wrap_sol hu) (wrap_sol hv) _
    ((ho.rep hu).mem.mp h₁) ((ho.rep hv).mem.mp h₂)
  rw [← realize_B,(ho.rep hu).steady ho.isOpen (wrap_sol hu) hq,map_zero]
  exact Submodule.zero_mem _

end SingleControl.Theorems.Overlap
