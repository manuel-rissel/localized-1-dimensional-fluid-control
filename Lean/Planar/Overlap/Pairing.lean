module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.AverageCurl
public import Planar.Overlap.DualLimit
public import Planar.Overlap.Span
public import Planar.Dependency.Steadiness
public import Planar.TwoDisk.Interactions

/-! # The nearly tangent vortex argument in one chart

The annihilator formulation works for the bounded domain and for a
flat patch of the torus. Only differences with the original circular
vortex are needed. The limit argument uses the uniform second derivative
estimates that give the strong whole-plane tensor limit.
-/

@[expose] public noncomputable section
namespace Planar.Overlap
open Set Filter MeasureTheory FlowAnalysis Planar.Interior Planar.Interior.Shifts
open Planar.Interior.TwoDisk (Supported Steady relocate moved_inside subdisk_same)
open PhysicalStress (stressDivergence mixedStress)
open GlobalVectorCalculus (planarCurl)
open scoped ContDiff Topology
set_option maxHeartbeats 1000000

def vortex (s : ℝ) (p : Plane) := fun x => Cutoff.smallW s (x-p)

variable {O : Set Plane} {s r ρ : ℝ} {p z : Plane} {H : Plane → ℝ}
  {A : Submodule ℝ (Plane → Plane)}

theorem vortex_supported (hs : 0 < s) (hsr : s < r) (p : Plane) :
    Supported (disk p r) (vortex s p) where
  smooth := (Cutoff.smallW_contDiff s).comp (contDiff_id.sub contDiff_const)
  compact := (Cutoff.smallW_hasCompactSupport hs).comp_homeomorph (Homeomorph.subRight p)
  inside := by
    intro x hx
    have he : x-p ∈ tsupport (Cutoff.smallW s) :=
      tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) hx
    exact lt_of_le_of_lt (Cutoff.smallW_tsupport_subset s he)
      (pow_lt_pow_left₀ hsr hs.le (by decide : (2:ℕ) ≠ 0))
  sol := Profile.div_at (Cutoff.seedCoefficient_contDiff s) p

theorem vortex_steady (s : ℝ) (p : Plane) : Steady (vortex s p) :=
  funext (Dependency.steady_at_centre (Cutoff.seedCoefficient_contDiff s) p)

theorem vortex_relocate (s : ℝ) (p q : Plane) :
    relocate p q (vortex s p) = vortex s q := by
  funext x
  simp only [relocate,vortex,show x + (p-q)-p = x-q by abel]

theorem target_pairing (hi : LocallyIntegrable H volume)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      (∫ x, H x * TwoDisk.mixed u v x) = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hp : disk p r ⊆ O) (hz : disk z (4*ρ) ⊆ O)
    (hd : Disjoint (tsupport (vortex s p)) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    (n : Plane) (hn : sq n = 1) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ disk z (ρ-r)) :
    (∫ x, H x * planarCurl (stressDivergence (target n φ)) x) = 0 := by
  have hC := vortex_supported hs hsr p
  have hS := vortex_steady s p
  have hρ : 0 < ρ := hs.trans (hsr.trans hr)
  have hsub : disk z ρ ⊆ disk z (3*ρ) := subdisk_same hρ (by linarith)
  refine tendsto_nhds_unique (dual_limit hn hs hc hφ hi) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht'
  symm
  refine average_annihilated hn hφ hc hi ?_
  intro y hy
  obtain ⟨ha,hb⟩ := centres_in_disk hn ht'.1 ht'.2 hsr hr (y := y) (z := z) (hu hy)
  have ha' := hsub (show y+t • n ∈ disk z ρ from ha)
  have hb' := hsub (show y-t • n ∈ disk z ρ from hb)
  have hv := moved_inside (hs.trans hsr) hr hC ha'
  have hw := moved_inside (hs.trans hsr) hr hC hb'
  have hv' := hd.symm.mono_left hv.inside
  have hw' := hd.symm.mono_left hw.inside
  have h := hint _ _ ((hv.mono hz).sub (hC.mono hp)) ((hw.mono hz).sub (hC.mono hp))
    ((hS.relocate _ _).sub hS hv') (ht _ ha') (ht _ hb')
  rw [TwoDisk.mixed_sub hS hv' hw'] at h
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

theorem stress_pairing (hi : LocallyIntegrable H volume)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      (∫ x, H x * TwoDisk.mixed u v x) = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hp : disk p r ⊆ O) (hz : disk z (4*ρ) ⊆ O)
    (hd : Disjoint (tsupport (vortex s p)) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    (S : Entry → Plane → ℝ) (hS : ∀ j, ContDiff ℝ ∞ (S j))
    (hc : ∀ j, HasCompactSupport (S j)) (he : ∀ j, tsupport (S j) ⊆ disk z (ρ-r)) :
    (∫ x, H x * planarCurl (stressDivergence S) x) = 0 :=
  tensor_span hi (target_pairing hi hint hs hsr hr hp hz hd ht) S hS hc he

theorem geometric_pairing (hi : LocallyIntegrable H volume)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ A → v ∈ A →
      (∫ x, H x * TwoDisk.mixed u v x) = 0)
    (hs : 0 < s) (hsr : s < r) (hr : r < ρ) (hp : disk p r ⊆ O) (hz : disk z (4*ρ) ⊆ O)
    (hd : Disjoint (tsupport (vortex s p)) (disk z (4*ρ)))
    (ht : ∀ x ∈ disk z (3*ρ), relocate p x (vortex s p) - vortex s p ∈ A)
    {u v : Plane → Plane} (hu : Supported (disk z (ρ-r)) u) (hv : Supported (disk z (ρ-r)) v) :
    (∫ x, H x * TwoDisk.mixed u v x) = 0 :=
  mixed_pairing hi (target_pairing hi hint hs hsr hr hp hz hd ht) hu hv

end Planar.Overlap
