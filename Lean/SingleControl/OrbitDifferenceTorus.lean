module
public import SingleControl.OrbitDifferenceTorusVariation
public import SingleControl.EnergyTorus
import Mathlib.Tactic.Ring

/-! # Periodic return in both periodic Sobolev topologies -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale)
open ControlFoundations.AdjointMean (average)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

theorem shift_zero (A : Submodule ℝ H1) (Y : ℝ → SmoothField) : Shift A Y 0 := by
  intro t
  have h := polarization (Y t) (Y t)
  rw [Planar.TorusCriterion.diagonal,two_smul] at h
  have h' := sub_eq_self.mp h.symm
  rw [sub_zero,h']
  exact A.zero_mem

theorem torus_step (hy : Entire F Y) (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hS : 0 < S) (hY : Function.Periodic Y S) (hs : s ∈ Icc (0:ℝ) S)
    (he : Shift A Y s) (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A) :
    realize 1 (Y (-s)) ∈ A := by
  have hend : Y S = Y 0 := by simpa only [zero_add] using hY 0
  have hp := linear_preserves (hy.driven S) hr hS hy.zero (fun _ _ => hy.mean _) h₀
    (by rwa [hend]) hf
  have ht := torus_variation hy hc hp (left_mem_Icc.mpr hS.le) (shift_zero A Y) h₀ hf
  rw [sub_zero,hend] at ht
  have hd := A.sub_mem ht h₀
  rw [add_sub_cancel_left] at hd
  have hD : realize 1 (tangent F (Y S)) ∈ A := by
    rw [hend]
    simpa only [inv_smul_smul₀ hS.ne'] using A.smul_mem S⁻¹ hd
  have h := A.sub_mem (torus_variation hy hc hp hs he h₀ hf) (A.smul_mem (S-s) hD)
  rwa [add_sub_cancel_right,show S-s = -s+S by ring,hY] at h

theorem torus_periodic (hy : Entire F Y) (hc : IsClosed (A : Set H1)) (hr : Returns A)
    (hS : 0 < S) (hY : Function.Periodic Y S)
    (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S) (hd : ∀ s ∈ Ioo a b, Shift A Y s)
    (t : ℝ) : realize 1 (Y t) ∈ A := by
  refine Planar.Interior.WallEvolution.cover_period (p := fun v => realize 1 v ∈ A)
    hS hY hab ?_ h₀ t
  intro u s hu hs
  have hp : Function.Periodic (fun t => Y (u+t)) S :=
    fun t => by simpa only [add_assoc] using hY (u+t)
  have he : Shift A (fun t => Y (u+t)) s := by
    intro t
    simp only [← add_sub_assoc]
    exact hd s hs _
  simpa only [sub_eq_add_neg] using torus_step (hy.shift u) hc hr hS hp
    (Ioo_subset_Icc_self (hi hs)) he (by rwa [add_zero]) hf

open SmoothCurlSeparation (realize_mem_lifted closed_lifted)

/-- A closed space with either return property, in energy or H¹, need
only contain the convection of each shifted difference. -/
theorem periodic_torus {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}
    (hm : m ≤ 1) (hy : Entire F Y) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hr : Energy.Torus.Stable m k E) (hS : 0 < S) (hY : Function.Periodic Y S)
    (h₀ : realize m (Y 0) ∈ E) (hf : realize m F ∈ E)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S)
    (hd : ∀ s ∈ Ioo a b, ∀ t : ℝ, realize m (B (Y (t-s)-Y t)) ∈ E)
    (t : ℝ) : realize m (Y t) ∈ E := by
  have he := realize_mem_lifted (A := E) hm
  exact (he _).mp (torus_periodic hy (closed_lifted hc hm) (hr.pull hm) hS hY
    ((he _).mpr h₀) ((he _).mpr hf) hab hi (fun s hs t => (he _).mpr (hd s hs t)) t)

end SingleControl.OrbitDifference
