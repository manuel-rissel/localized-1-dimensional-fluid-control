module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Pairing
public import Planar.Dependency.Differences
public import Planar.Dependency.Setup

/-! # The circular seed in a translated chart of either domain -/

@[expose] public noncomputable section
namespace Planar.Dependency
open LocalizedBoundary.Spatial
local notation "χ" => Complex.equivRealProdCLM

theorem translated_seed (a : ℝ) (z : Plane) :
    moveChart z (seed a) = Overlap.vortex (a/1000) (z + χ (Centres.p a)) := by
  funext x
  change Profile.atCentre _ (Profile.p a) (x-z) =
    FlowAnalysis.Cutoff.smallW (a/1000) (x-(z+Profile.p a))
  rw [sub_add_eq_sub_sub]
  rfl

end Planar.Dependency
