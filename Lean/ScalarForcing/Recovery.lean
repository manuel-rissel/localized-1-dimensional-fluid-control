module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Grid
public import ScalarForcing.Probe
public import ScalarForcing.Orbit
public import ScalarForcing.Spare

/-!
# Local forcing from one moving pair of vortices

The pressure probe removes the rotational obstruction. We pass directly
from the local stress tests to all compactly supported sources of zero
integral without isolating any constituent of the actuator.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev
open KillingRigidity Disk ForcedGeometry
open MeasureTheory LocalTorusForcing TorusFourier PhysicalMean LocalLift Periodization
open SmoothFamily (LocalForcingAvailable)

attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {a : ℝ}

/-- Nonzero interaction with a zero-torque probe, on the actual square torus. -/
theorem nonzero_torque (ha : 0 < a) (hs : a < 1/10) :
    ∃ q r : localTests (region a), D4 q ∧ D4 r ∧ torque q q = 0 ∧
      torque q r + torque r q ≠ 0 := by
  obtain ⟨q,hq,ht,hc,hne⟩ := probe ha hs
  by_contra! hn
  obtain ⟨c,h⟩ := Detection.constant_collar ha hs hc (fun r hr => hn q r hq hr ht)
  exact hne c h

theorem local_forcing_of_pairs (H : Rules A) (hM : MixedClosure A)
    (ha : 0 < a) (hs : a < 1/10) (hm : LensPairs A ha) :
    LocalForcingAvailable m A (toTorus '' region a) := by
  have hw := witness_of_torque H hM ha hs hm
    (nonzero_torque ha hs)
  intro F hF hμ
  have hr : (0:ℝ) < 1/4 := by norm_num
  have hrR : (1:ℝ)/4 < 1/3 := by norm_num
  have hR : (1:ℝ)/3 < 1/2 := by norm_num
  have hb := hF.trans (Set.image_mono (small hs))
  let f := LocalLift.lift hr hrR 0 (F : (ℝ × ℝ) → (ℝ × ℝ))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := lift_contDiff hr hrR 0 (smooth F)
  have hc : HasCompactSupport f := lift_hasCompactSupport hr hrR 0 F
  have hfs : tsupport f ⊆ region a := lift_support hs F hF
  have hper := periodize_lift hr hrR hR 0 F hb
  have hmean : (∫ p, f p) = 0 := (integral_lift hr hrR hR 0 F hb).trans hμ
  have hv := ControlFoundations.ScalarForcing.local_vectors H ha hs hm hw (DistributionVortex.vectorTestOfSmoothCompact hf hc hfs) hmean
  rw [PhysicalPeriodicLocalUniversality.forcing_eq_projection_realize
    m f hf hc hfs F hper] at hv
  exact hv

theorem recover_local (H : Rules A) (hM : MixedClosure A)
    (ha : 0 < a) (hs : a < 1/10) (h0 : realize m (rotW ha 0) ∈ A)
    (hi : Inserts A ha) :
    LocalForcingAvailable m (pull (CircularReduction.center a 0) A) (toTorus '' region a) := by
  have hm := spare_motion H ha hs h0 hi
  have H' := H.pullback (CircularReduction.center a 0)
  exact local_forcing_of_pairs H' (hM.pullback (CircularReduction.center a 0)) ha hs
    (hm.pairs H' hs)

end ControlFoundations.ScalarForcing
