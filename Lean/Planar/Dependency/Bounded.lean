module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Setup
public import Planar.Dependency.Differences
public import Planar.TwoDisk.Bounded

/-!
# The three-vortex construction in a bounded domain

Apply the bounded-domain two-disk criterion at the origin. At a general centre the same argument
is applied after translating its rotation rule, without translating the
global PDE problem or changing the boundary chart. Theorem 4.2 for bounded domains then
supplies the requested endpoint in the original phase space.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open Planar.Interior.WallEvolution
set_option maxHeartbeats 1500000
local notation "χ" => Complex.equivRealProdCLM
variable {Ω Γ : Set Plane} {z : Plane} {A M C : Plane → Plane}
  {m n : ℂ} {b R L κ η d a : ℝ}

private theorem translated_local {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}
    (h : Setup (disk 0 d) m n b R L κ η A M C) (hi : disk z d ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (hr : Returns.Stable (rule dom) E)
    (hw : moveChart z (A+M+C) ∈ wall E) :
    ∃ y r, 0 < r ∧ closure (disk y r) ⊆ Ω ∧ LocalConvections E (disk y r) := by
  obtain ⟨y,hD,hd,ht⟩ := translated_differences h hi (wall_rotates hc hr) hw
  have hρ : 0 < R/8 := by linarith [h.geo.radius]
  have hC := move_inside h.small z
  obtain ⟨r,hr',hb,hs⟩ := shrink hρ hC.compact hC.inside
  have hB : disk (z+χ n) r ⊆ Ω := move_disk
    ((subdisk_same hr' (show r ≤ b by linarith [h.geo.bound])).trans
      ((h.geo.inner h.geo.orbit).trans h.inside)) hi
  have hu : Supported (disk (z+χ n) r) (moveChart z C) := {hC with inside := hs}
  exact ⟨y,R/8-r,sub_pos.mpr hb,
    (closure_disk_small (sub_pos.mpr hb) (by linarith)).trans hD,
    local_of_differences hc (interacts hc hr) hr' hb hB hD hu (move_ne_zero h.nonzero z)
      (move_steady h.third z) hd ht⟩

/-- The bounded-domain two-disk criterion for the prescribed profile at any admissible centre. -/
theorem explicit_profile_saturation (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) :
    ∃ w : X Ω, (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧
      LocallySaturating dom {w} := by
  have h := physical_setup ha
  by_cases hz : z = 0
  · subst z
    obtain ⟨w,he,hs,_⟩ := bounded_two_disk_control dom hi h
    exact ⟨w,by rwa [Profile.W,raw_sum],hs⟩
  obtain ⟨w,he,_⟩ := Profile.jet dom Subset.rfl ha (z := z) (fun _ hx => hi hx)
  have hw : moveChart z (outer a + middle a + seed a) ∈ wall (generated dom {w}) := by
    refine ⟨w,Returns.contains (rule dom) {w} (mem_singleton w),?_⟩
    have hu : moveChart z (outer a + middle a + seed a) = Profile.raw a z := by
      rw [← raw_sum]
      exact funext fun x => (raw_translate a z x).symm
    rw [hu]
    exact he
  exact ⟨w,he,translated_local h hi (Returns.closed (rule dom) {w})
    (Returns.stable (rule dom) {w}) hw⟩

/-- Theorem 2.1 through the local saturation criterion of §§4 and 5.
The statement is identical to the original bounded-domain target. -/
theorem theorem_2_1_by_criteria : InteriorStatement := by
  intro Ω Γ ω dom hsub _ _ z a ha hω c
  have hi : disk z (3*a) ⊆ Ω := fun x hx => hsub (hω x hx)
  obtain ⟨w,he,hs⟩ := explicit_profile_saturation dom ha hi
  have hw := Seed.curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    ((Profile.localized ha hω).trans hsub) (Profile.solenoidal ha z) he
  let W : Unit → X Ω := fun _ => w
  have hs' : LocallySaturating dom (range W) := by
    rwa [show range W = {w} from range_const]
  have h := bounded_control_of_saturation dom c (fun _ => hw) hs'
  refine ⟨w,he,?_⟩
  intro ν T hν hT x hx F hF k L v ε hε
  obtain ⟨α,hα,y,hend,hd,hL⟩ :=
    h ν T (T/2) hν (half_pos hT) (half_lt_self hT) x hx F hF k L v ε hε
  have hdrive : Multiple.drive F W α = load F (val Ω w) (α ()) := by
    funext t
    simp [Multiple.drive,W,load]
  rw [hdrive] at hend
  exact ⟨α (),⟨(hα ()).smooth,(hα ()).compact,
    (hα ()).support.trans (Ioo_subset_Ioo (by linarith) le_rfl)⟩,y,hend,hd,hL⟩

end Planar.Dependency
