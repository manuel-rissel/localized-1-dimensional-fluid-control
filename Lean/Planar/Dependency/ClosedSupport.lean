module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Setup
public import Planar.TwoDisk.ClosedSupport

/-!
# The literal radius of the middle disk for the three-vortex construction

The closed support condition of (5.1) holds at b = a/10 for both
realizations of the explicit profile. Only the auxiliary open disk used
inside the proof of the two-disk criterion needs a larger radius.
-/

@[expose] public noncomputable section
namespace Planar.Dependency
open Set LocalizedBoundary.Spatial Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open ControlFoundations.RadialCutoffs (rho rho_eq_zero)
variable {a : ℝ}

theorem cell_middle_support (a : ℝ) :
    tsupport (cellMiddle a) ⊆ {x | Profile.sq (x-Profile.c a) ≤ (a/10)^2} := by
  apply closure_minimal
  · intro x hx
    change Profile.sq (x-Profile.c a) ≤ (a/10)^2
    by_contra! h
    have hh : rho false (a/50) (Profile.sq (x-Profile.c a)) = 0 :=
      rho_eq_zero _ (by linarith)
    exact hx (by simp [cellMiddle,Profile.atCentre,Profile.spin,← sub_eq_add_neg,hh])
  · apply isClosed_le _ continuous_const
    unfold Profile.sq
    fun_prop

private theorem at_cutoff (ha : 0 < a) {A M : Plane → Plane}
    (h : Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 1 A M (seed a))
    (hm : tsupport M ⊆ {x | Profile.sq (x-Profile.c a) ≤ (a/10)^2}) :
    ClosedSetup (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1 A M (seed a) := by
  obtain ⟨hr,hb,_,hp,_,hd,hh⟩ := three_vortex_geometry ha le_rfl (by linarith)
  refine ⟨⟨hr,hb,hp,hd,hh⟩,?_,h.outer,⟨h.middle.smooth,h.middle.compact,hm,h.middle.sol⟩,
    h.small,h.first,h.second,h.third,h.rigid,h.rigidM,h.rate,h.rateM,h.nonzero⟩
  rw [map_zero]
  exact closure_disk_small (by positivity) (by linarith)

theorem physical_setup_closed (ha : 0 < a) :
    ClosedSetup (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1
      (outer a) (middle a) (seed a) :=
  at_cutoff ha (physical_setup ha) (middle_support ha)

theorem cell_setup_closed (ha : 0 < a) :
    ClosedSetup (disk 0 (3*a)) a (Centres.p a) (a/10) (a/20) (2*a) 1 1
      (cellOuter a) (cellMiddle a) (seed a) :=
  at_cutoff ha (cell_setup ha) (cell_middle_support a)

end Planar.Dependency
