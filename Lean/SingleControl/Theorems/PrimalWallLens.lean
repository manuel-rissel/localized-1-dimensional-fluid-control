module

public import SingleControl.Theorems.OverlapBounded
public import Planar.Overlap.Seed
public import Planar.Dependency.Differences
public import Planar.TwoDisk.Bounded
public import Planar.Dependency.Setup
import Mathlib.Tactic.Linarith

/-! # The bounded three-vortex patch via the projected overlap stress -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalWall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Dependency
open FlowAnalysis.PhysicalStress (mixedStress stressDivergence mixedStress_divergence_of_solenoidal)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open Planar.Overlap (vortex Entry)
open scoped ContDiff

variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)} {s r ρ a : ℝ} {p z : Plane}

private theorem diagonal_support (u : Plane → Plane) (j : Entry) :
    Function.support (mixedStress u u j) ⊆ Function.support u := by
  intro x hx
  by_contra hn
  have h : u x = 0 := not_not.mp hn
  apply hx
  cases j <;> simp [mixedStress,FlowAnalysis.LensRotation.mixedEntry,h]

/-- Test the stress projection with the diagonal tensor of an arbitrary
localized incompressible velocity. No disjointness of the original seed
from the target disk is needed. -/
theorem local_of_stress (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (hi : Interacts dom E) (hs : 0 < s) (hsr : s < r) (hr : r < ρ)
    (hz : disk z (4*ρ) ⊆ Ω)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ wall E) :
    LocalConvections E (disk z (ρ-r)) := by
  intro u hu hk hD hd
  have he : stressDivergence (mixedStress u u) = FlowAnalysis.CoreTransportSobolev.physicalMixed u u :=
    funext fun x => mixedStress_divergence_of_solenoidal
      (hu.differentiable (by simp) x) (hu.differentiable (by simp) x) (hd x) (hd x)
  have hem : planarCurl (stressDivergence (mixedStress u u)) = TwoDisk.mixed u u := by
    rw [he]
    exact funext (FlowAnalysis.LinearizedVorticity.planarCurl_physicalMixed_of_solenoidal hu hu hd hd)
  obtain ⟨_,w,_,hw,_,hm⟩ := Overlap.bounded dom (Energy.identity Ω) hc hi hs hsr hr hz ht
    (mixedStress u u) (FlowAnalysis.VortexTransport.mixedStress_contDiff hu hu)
    (fun j => hk.mono (diagonal_support u j))
    (fun j => (closure_mono (diagonal_support u j)).trans hD)
  refine ⟨(1/2 : ℝ) • w,E.smul_mem _ hm,?_⟩
  rw [map_smul]
  rw [hem] at hw
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (curl Ω w),hw] with x h hx
  rw [h,Pi.smul_apply,hx,smul_eq_mul,TwoDisk.mixed]
  ring

/-- The two rotations produce differences of translates of the actual
circular seed. The disk of radius a/320 lies inside their overlap region. -/
theorem patch (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (hr : Returns.Stable (rule dom) E)
    (hw : moveChart z (outer a + middle a + seed a) ∈ wall E) :
    ∃ y, closure (disk y (a/320)) ⊆ Ω ∧ LocalConvections E (disk y (a/320)) := by
  obtain ⟨y,hD,_,ht⟩ := translated_differences (physical_setup ha) hi (wall_rotates hc hr) hw
  rw [translated_seed] at ht
  have hL := local_of_stress dom hc (interacts hc hr) (by positivity : 0 < a/1000)
    (by linarith : a/1000 < a/320) (by linarith : a/320 < a/20/8) hD ht
  rw [show a/20/8-a/320 = a/320 by ring] at hL
  exact ⟨y,(closure_disk_small (by positivity) (by linarith)).trans hD,hL⟩

end SingleControl.Theorems.PrimalWall
