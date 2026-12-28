module
public import Planar.Overlap.Pairing
public import SingleControl.DiskInteractions
import Mathlib.Tactic.Linarith

/-! # The radial stress calculation without a separation assumption on the seed -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Overlap
open Set Filter MeasureTheory FlowAnalysis Planar Planar.Interior
open Planar.Interior.Shifts (disk mem_disk)
open TwoDisk (Supported Steady relocate moved_inside subdisk_same)
open Planar.Overlap (vortex vortex_supported vortex_steady vortex_relocate Entry Plane)
open PhysicalStress (stressDivergence mixedStress)
open GlobalVectorCalculus (planarCurl)
open scoped ContDiff Topology
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm

variable {O : Set Plane} {s r ρ : ℝ} {p z : Plane} {H : Plane → ℝ}
  {A : Submodule ℝ (Plane → Plane)} {C : Plane → Plane}

/-- Subtract one distant copy from each translate. This leaves their
interaction unchanged even when the original seed overlaps either. -/
theorem paired {P : (Plane → ℝ) → Prop}
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      P (TwoDisk.mixed u v))
    (hr : 0 < r) (hrρ : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (hC : Supported (disk p r) C) (hs : Steady C)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x C - C ∈ A)
    {x y : Plane} (hx : x ∈ disk z (3*ρ)) (hy : y ∈ disk z (3*ρ)) :
    P (TwoDisk.mixed (relocate p x C) (relocate p y C)) := by
  obtain ⟨a,ha,hxa,hya⟩ := Disk.distant_centre (ℭ x) (ℭ y) (ℭ z) hr hrρ
  have ha' : χ a ∈ disk z (3*ρ) := by
    rw [mem_disk (by linarith : 0 < 3*ρ),dist_eq_norm,
      ContinuousLinearEquiv.symm_apply_apply]
    exact ha
  have ha'' := (moved_inside hr hrρ hC ha').mono hz
  have hdx : Disjoint (disk x r) (disk (χ a) r) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using TwoDisk.disjoint_disks hr hr hxa
  have hdy : Disjoint (disk y r) (disk (χ a) r) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using TwoDisk.disjoint_disks hr hr hya
  have ht' (w : Plane) (hw : w ∈ disk z (3*ρ)) : relocate p w C - relocate p (χ a) C ∈ A := by
    simpa only [sub_sub_sub_cancel_right] using A.sub_mem (ht w hw) (ht _ ha')
  have hd₁ := hdx.mono (hC.relocate x).inside (hC.relocate (χ a)).inside
  have hd₂ := hdy.mono (hC.relocate y).inside (hC.relocate (χ a)).inside
  have hs' := hs.relocate p (χ a)
  have h := hint _ _ (((moved_inside hr hrρ hC hx).mono hz).sub ha'')
    (((moved_inside hr hrρ hC hy).mono hz).sub ha'')
    ((hs.relocate p x).sub hs' hd₁) (ht' x hx) (ht' y hy)
  rwa [TwoDisk.mixed_sub hs' hd₁ hd₂] at h

theorem elementary (hi : LocallyIntegrable H volume)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      (∫ x, H x * TwoDisk.mixed u v x) = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    (n : Plane) (hn : Planar.Overlap.sq n = 1) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ disk z (ρ-r)) :
    (∫ x, H x * planarCurl (stressDivergence (Planar.Overlap.target n φ)) x) = 0 := by
  have hC := vortex_supported hs hsr p
  have hS := vortex_steady s p
  have hρ : 0 < ρ := hs.trans (hsr.trans hr)
  have hsub : disk z ρ ⊆ disk z (3*ρ) := subdisk_same hρ (by linarith)
  refine tendsto_nhds_unique (Planar.Overlap.dual_limit hn hs hc hφ hi)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht'
  symm
  refine Planar.Overlap.average_annihilated hn hφ hc hi ?_
  intro y hy
  obtain ⟨ha,hb⟩ := Planar.Overlap.centres_in_disk hn ht'.1 ht'.2 hsr hr
    (y := y) (z := z) (hu hy)
  have ha' := hsub (show y+t • n ∈ disk z ρ from ha)
  have hb' := hsub (show y-t • n ∈ disk z ρ from hb)
  have hv := moved_inside (hs.trans hsr) hr hC ha'
  have hw := moved_inside (hs.trans hsr) hr hC hb'
  have h := paired (P := fun w => (∫ x, H x * w x) = 0) hint (hs.trans hsr) hr hz hC hS ht ha' hb'
  have he : stressDivergence (mixedStress (relocate p (y+t • n) (vortex s p))
      (relocate p (y-t • n) (vortex s p))) =
      CoreTransportSobolev.physicalMixed (relocate p (y+t • n) (vortex s p))
        (relocate p (y-t • n) (vortex s p)) :=
    funext fun x => PhysicalStress.mixedStress_divergence_of_solenoidal
      (hv.smooth.differentiable (by simp) x) (hw.smooth.differentiable (by simp) x)
      (hv.sol x) (hw.sol x)
  have he' := funext (LinearizedVorticity.planarCurl_physicalMixed_of_solenoidal
    hv.smooth hw.smooth hv.sol hw.sol)
  rw [← he] at he'
  rw [vortex_relocate,vortex_relocate] at h he'
  change (∫ x, H x * planarCurl (stressDivergence (mixedStress (vortex s (y+t • n))
    (vortex s (y-t • n)))) x) = 0
  rw [he']
  exact h

theorem symmetric (hi : LocallyIntegrable H volume)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      (∫ x, H x * TwoDisk.mixed u v x) = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hz : disk z (4*ρ) ⊆ O)
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    (S : Entry → Plane → ℝ) (hS : ∀ j, ContDiff ℝ ∞ (S j))
    (hc : ∀ j, HasCompactSupport (S j)) (he : ∀ j, tsupport (S j) ⊆ disk z (ρ-r)) :
    (∫ x, H x * planarCurl (stressDivergence S) x) = 0 :=
  Planar.Overlap.tensor_span hi (elementary hi hint hs hsr hr hz ht) S hS hc he

end SingleControl.Theorems.Overlap
