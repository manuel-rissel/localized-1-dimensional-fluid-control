module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.SingleRotation

/-!
# Interior control by the explicit three-vortex field

This proof works directly on the closed space of universally accessible
directions. The constant groups preserve this space. The two periodic
returns give the translated differences used for local saturation. The
classification of the annihilator and the last free interval yield
exact finite-dimensional observations in the strong velocity norm.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology
variable {Ω Γ ω : Set Plane} {w : X Ω} {z : Plane} {a : ℝ}

namespace Passage
open Shifts

theorem classification (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) (hm : w ∈ Seed.universal w) :
    Propagates (Seed.universal w) ∧ Nonempty (TraceData (Seed.universal w)) := by
  obtain ⟨y,hy,hsep,hmove⟩ := translated_seed dom ha hΩ hw hm
  have hρ : 0 < a/160 := by positivity
  have hr : 0 < a/1000 := by positivity
  have hh : a/1000 < a/160 := by linarith
  have h₀ := seed_inside (k := Seed.stream (a/1000)) ha hΩ (fun _ => Seed.stream_support)
  have hc := Seed.universal_closed w
  have he := constant_stable dom w
  have hpair := translated_pairs hc he (constant_paths dom Ω).paths
    hr hh (Seed.stream_smooth _) (Seed.stream_compact hr) (fun _ => Seed.stream_support)
    (Seed.self_zero _) h₀ hy hsep hmove
  let D := disk y (a/160-a/1000)
  have ho : IsOpen D := disk_open _ _
  have hn : D.Nonempty := disk_nonempty _ (sub_pos.mpr hh)
  have hd : D ⊆ Ω := by
    intro x hx
    apply hy
    rw [mem_disk (by positivity)]
    exact ((mem_disk (sub_pos.mpr hh)).mp hx).trans (by linarith)
  have hl := seed_local dom hc hr hh hd hpair
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact Tests.classification ho hd hn hl (Tests.traceRich dom ho hn hd hG) hG.flux
    (Tests.allValues dom ho hd hn) (constant_paths dom D).paths hc he

theorem all_directions (dom : Domain Ω Γ) (hsub : ω ⊆ Ω) (ha : 0 < a)
    (hω : ∀ x, Profile.sq (x-z) < (3*a)^2 → x ∈ ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) (hz : circulation w = 0) :
    ∀ v : X Ω, circulation v = 0 → v ∈ Seed.universal w := by
  have hΩ : disk z (3*a) ⊆ Ω := fun x hx => hsub (hω x hx)
  have hloc := (Profile.localized ha hω).trans hsub
  have htest := Seed.curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    hloc (Profile.solenoidal ha z) hw
  have hm := Seed.universal_mem dom htest
  obtain ⟨hpol,⟨htr⟩⟩ := classification dom ha hΩ hw hm
  exact eliminate_moment _ (Seed.universal_closed w) (moment_form_of_traces dom hpol htr)
    (fun o _ => ⟨w,hm,hz,(profile_moment_neg dom ha hloc hw o).ne⟩)

theorem controls (dom : Domain Ω Γ) (c : Chart Ω Γ)
    (hu : ∀ v : X Ω, circulation v = 0 → v ∈ Seed.universal w) :
    Controls c (val Ω w) := by
  intro ν T hν hT u₀ hx F hf k L v ε hε
  have hj : LastJumps c ν T u₀ F (val Ω w) := by
    intro b hb K _ _ _ _ _ _ _
    have hb₀ := (half_pos hT).trans hb.1
    have hfb := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2.le))
    exact Seed.families_dense (K := K) dom c hν hb₀ hx hfb hu _
  obtain ⟨y,⟨α,hα,hy⟩,he,hl⟩ := control_of_last_jumps dom hν hT hx hf hj L v ε hε
  exact ⟨α,hα,y,hy,he,hl⟩

end Passage

/-- Theorem 2.1 with the field (2.1), chosen before the viscosity,
time, initial condition, forcing and observation. -/
theorem theorem_2_1 : InteriorStatement := by
  intro Ω Γ ω dom hsub _ _ z a ha hω c
  obtain ⟨w,hw,hcirc⟩ := Profile.jet dom hsub ha hω
  exact ⟨w,hw,Passage.controls dom c (Passage.all_directions dom hsub ha hω hw hcirc)⟩

end Planar.Interior
