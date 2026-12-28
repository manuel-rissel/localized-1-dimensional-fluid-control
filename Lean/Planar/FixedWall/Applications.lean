module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedWall.Control
public import Planar.AngularExample.Explicit
public import Planar.Dependency.Bounded
public import Planar.Overlap.WallProfile

/-!
# Applications of the fixed-data criterion

Both proofs of local saturation for the translated profile (2.1)
feed into the same fixed-data control theorem. We also identify the
fixed-data space for the balanced profile in Example 6.3.
-/

@[expose] public noncomputable section
namespace Planar.Interior.FixedWall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Shifts WallEvolution Passage TwoDisk
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

private theorem of_saturation
    (hsat : ∀ {Ω Γ : Set Plane} {z : Plane} {a : ℝ}, ∀ dom : Domain Ω Γ,
      0 < a → disk z (3*a) ⊆ Ω → ∃ w : X Ω,
        (⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) ∧ LocallySaturating dom {w}) :
    InteriorStatement := by
  intro Ω Γ ω dom hsub _ _ z a ha hω c
  have hi : disk z (3*a) ⊆ Ω := fun x hx => hsub (hω x hx)
  obtain ⟨w,he,hs⟩ := hsat dom ha hi
  let W : Unit → X Ω := fun _ => w
  have hw : Profiles W := fun _ => ⟨Profile.W a z,Profile.smooth ha z,Profile.compact ha z,
    (Profile.localized ha hω).trans hsub,Profile.solenoidal ha z,he⟩
  have hs' : LocallySaturating dom (range W) := by
    rwa [show range W = {w} from range_const]
  have h := bounded_control_of_saturation dom c hw hs'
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

/-- Theorem 2.1 from the translated two-disk criterion for the explicit profile,
followed by the fixed-data argument of Theorem 4.2 and Proposition 3.3. -/
theorem theorem_2_1 : InteriorStatement :=
  of_saturation (fun dom ha hi => Dependency.explicit_profile_saturation dom ha hi)

/-- The same endpoint by the shrinking lens argument. -/
theorem theorem_2_1_overlap : InteriorStatement := by
  apply of_saturation
  intro Ω Γ z a dom ha hi
  obtain ⟨w,he,hs,_⟩ := Dependency.explicit_profile_saturation_by_overlap dom ha hi
  exact ⟨w,he,hs⟩

open AngularExample (Placement balanced one)

/-- Example 6.3 for every individual force. Choose the profile and the
angular complement once, before fixing viscosity, horizon or force. -/
theorem angular_moment_example (dom : Domain Ω Γ) {o x y : Plane} {a σ : ℝ} (ho : diskAt Ω o)
    (ha : 0 < a) (hi : disk 0 (3*a) ⊆ Ω) (h : Placement a σ x y) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[volume.restrict Ω] vectorEquiv ∘ balanced a σ o x y ∧
      LocallySaturating dom {w} ∧ moment o w = 0 ∧ Observes (val Ω w) ∧
      (∀ v, v ∈ generated dom {w} ↔ circulation v = 0 ∧ moment o v = 0) ∧
      ∃ U V Z : Data Ω, DiskControl.Chain dom o U V Z ∧
        ∃ z : X Ω, z = (moment o (state dom V))⁻¹ • state dom V ∧
          moment o z = 1 ∧ Disjoint (generated dom {w}) (ℝ ∙ z) ∧
          ∀ (ν T : ℝ) (F : ℝ → H Ω), 0 < ν → 0 < T →
            MemLp F 2 (volume.restrict (Icc 0 T)) →
            (∀ v, v ∈ space dom ν T F (one w) ↔ circulation v = 0) ∧
            z ∈ space dom ν T F (one w) ∧
            space dom ν T F (one w) = generated dom {w} ⊔ ℝ ∙ z ∧
            ∀ v ∈ space dom ν T F (one w), ∀ d : ℝ,
              v - d • z ∈ generated dom {w} ↔ d = moment o v := by
  obtain ⟨w,he,hl,hm,hobs,hgen,hspace,U,V,Z,hchain,z,hz,hn,hv,hs,hd,hu⟩ :=
    AngularExample.angular_moment_example dom ho ha hi h
  refine ⟨w,he,hl,hm,hobs,hgen,U,V,Z,hchain,z,hz,hn,hd,?_⟩
  intro ν T F hν _ hf
  have eq : space dom ν T F (one w) = Multiple.space dom (one w) :=
    le_antisymm (fun v h => (hspace v).mpr (space_circulation dom h))
      (universal_space_le dom hν hf)
  rw [eq]
  exact ⟨hspace,hv,hs,hu⟩

end Planar.Interior.FixedWall
