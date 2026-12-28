module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Wall
public import Planar.Overlap.Seed
public import Planar.TwoDisk.Bounded

/-! # The overlap proof for the prescribed profile in a bounded domain

The translated third summand has radius a/1000. Take ρ = a/160 and
r = a/320 in the shrinking lens argument. The resulting disk for (4.7) has radius a/320,
independently of the centre and of the physical wall.
-/

@[expose] public noncomputable section
namespace Planar.Dependency
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open Planar.Interior.WallEvolution
set_option maxHeartbeats 900000
local notation "χ" => Complex.equivRealProdCLM
variable {Ω Γ : Set Plane} {z : Plane} {a : ℝ}

/-- Local generation by the actual translated third summand. -/
theorem translated_overlap {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
    (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) (hc : IsClosed (E : Set (X Ω)))
    (hr : Returns.Stable (rule dom) E)
    (hw : moveChart z (outer a + middle a + seed a) ∈ wall E) :
    ∃ y, closure (disk y (a/320)) ⊆ Ω ∧ LocalConvections E (disk y (a/320)) := by
  have h := physical_setup ha
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h hi (wall_rotates hc hr) hw
  have hB : disk (z + χ (Centres.p a)) (a/320) ⊆ Ω :=
    move_disk ((subdisk_same (by positivity : 0 < a/320) (show a/320 ≤ a/8 by linarith)).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) hi
  rw [translated_seed] at hd ht
  have hL := Overlap.wall_local hc (interacts hc hr) (by positivity : 0 < a/1000)
    (by linarith : a/1000 < a/320) (by linarith : a/320 < a/20/8) hB hD hd ht
  rw [show a/20/8-a/320 = a/320 by ring] at hL
  exact ⟨y,(closure_disk_small (by positivity) (by linarith)).trans hD,hL⟩

/-- The bounded-domain profile (2.1) at every admissible centre. -/
theorem explicit_profile_saturation_by_overlap (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) :
    ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
      LocallySaturating dom {w} ∧ Observes (val Ω w) := by
  obtain ⟨w,he,_⟩ := Profile.jet dom Subset.rfl ha (z := z) (fun _ hx => hi hx)
  have hw : moveChart z (outer a + middle a + seed a) ∈ wall (generated dom {w}) := by
    refine ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),?_⟩
    have hu : moveChart z (outer a + middle a + seed a) = Profile.raw a z := by
      rw [← raw_sum]
      exact funext fun x => (raw_translate a z x).symm
    rw [hu]
    exact he
  obtain ⟨y,hD,hL⟩ := translated_overlap ha hi (Returns.closed (rule dom) {w})
    (Returns.stable (rule dom) {w}) hw
  have hs : LocallySaturating dom {w} := ⟨y,a/320,by positivity,hD,hL⟩
  have hk := Seed.curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    (Profile.localized ha (fun _ hx => hi hx)) (Profile.solenoidal ha z) he
  exact ⟨w,he,hs,single_observes dom hk hs⟩

/-- Theorem 2.1 using the nearly tangent overlap proof for (4.7). -/
theorem theorem_2_1_overlap : InteriorStatement := by
  intro Ω Γ ω dom hsub _ _ z a ha hω c
  have hi : disk z (3*a) ⊆ Ω := fun x hx => hsub (hω x hx)
  obtain ⟨w,he,_,ho⟩ := explicit_profile_saturation_by_overlap dom ha hi
  refine ⟨w,he,?_⟩
  intro ν T hν hT x hx F hF k L v ε hε
  obtain ⟨α,hα,s,hx',y,hy,hd,hL⟩ :=
    ho ν T (T/2) hν (half_pos hT) (half_lt_self hT) x hx F hF k L v ε hε
  refine ⟨α,⟨hα.smooth,hα.compact,hα.support.trans
    (Ioo_subset_Ioo (by linarith) le_rfl)⟩,y,?_,hd,hL⟩
  refine ⟨⟨s.U,s.u,s.ω,s.Dω,s.continuous,s.energy,s.value,s.curl,
    s.curl_continuous,s.curl_energy,s.momentum,?_,?_⟩,hx',hy⟩
  · exact fun t ht => (normalTrace_zero_iff c _).mpr (s.tangent t ht)
  · filter_upwards [s.wall] with t ht
    intro i q hq hk
    simpa using ht i q hq hk

end Planar.Dependency
