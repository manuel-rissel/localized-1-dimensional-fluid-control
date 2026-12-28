module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Criterion
public import Planar.Dependency.Bounded

/-! # Theorem 2.1 from the translated two-disk criterion and Proposition 3.3 -/

@[expose] public noncomputable section
namespace Planar.Approximation.Bounded
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Shifts Planar.Interior.WallEvolution

/-- Use the profile (2.1) at its prescribed centre, the saturation proof
of §5, Theorem 4.2 for bounded domains through (3.5), and the exact observation conclusion
of Proposition 3.3. The terminal velocity solves the original equation. -/
theorem theorem_2_1_by_criteria_via_3_3 : InteriorStatement := by
  intro Ω Γ region dom hsub _ _ z a ha hregion chart
  have hi : disk z (3*a) ⊆ Ω := fun p hp => hsub (hregion p hp)
  obtain ⟨w,hw,hs⟩ := Planar.Dependency.explicit_profile_saturation dom ha hi
  have hc := Seed.curl_test_mem dom (Profile.smooth ha z) (Profile.compact ha z)
    ((Profile.localized ha hregion).trans hsub) (Profile.solenoidal ha z) hw
  let W : Unit → X Ω := fun _ => w
  have hW : LocallySaturating dom (range W) := by
    rwa [show range W = {w} from range_const]
  have h := bounded_control_via_3_3 dom chart (fun _ => hc) hW
  refine ⟨w,hw,?_⟩
  intro ν T hν hT x hx F hf k L v ε hε
  obtain ⟨α,hα,y,hy,he,hL⟩ :=
    h ν T (T/2) hν (half_pos hT) (half_lt_self hT) x hx F hf k L v ε hε
  have heq : Multiple.drive F W α = load F (val Ω w) (α ()) := by
    funext t
    simp [Multiple.drive,W,load]
  rw [heq] at hy
  refine ⟨α (),⟨(hα ()).smooth,(hα ()).compact,?_⟩,y,hy,he,hL⟩
  exact (hα ()).support.trans (Ioo_subset_Ioo (sub_nonneg.mpr (half_lt_self hT).le) le_rfl)

end Planar.Approximation.Bounded
