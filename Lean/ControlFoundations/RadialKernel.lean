module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RadialKernelPlanar

/-!
# Viscous correction for separated sums of circular vortices

The componentwise negative Laplacian is local and commutes with
periodization. When two compact planar fields are separated and their
common support fits in a single periodic packet, the interaction of either
one with the negative Laplacian of the other has zero stress. Together with
the single-vortex pressure identity, this removes the viscous mixed term
for each separated composite used in the rotation argument.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RadialKernel

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions ViscousProfiles VortexTransport PeriodicStationarity
open MixedLinearity Profiles Stationarity PhysicalAffineReference

/-- The mixed Euler operator with the physical negative Laplacian in
the second argument. Its values are genuine projected Sobolev fields. -/
def mixedA (m : ℕ) (u v : SmoothField) : Sobolev (m : ℝ) :=
  projectedMixed m u (laplacian v) (smooth _) (smooth _) (periodic _) (periodic _)

theorem mixedA_add_left (m : ℕ) (u v w : SmoothField) :
    mixedA m (u+v) w = mixedA m u w + mixedA m v w :=
  projectedMixed_add_left m u v (laplacian w)
    (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)

theorem mixedA_add_right (m : ℕ) (u v w : SmoothField) :
    mixedA m u (v+w) = mixedA m u v + mixedA m u w := by
  have hl : laplacian (v+w) = laplacian v + laplacian w :=
    Subtype.ext (negativeLaplacian_add (smooth v) (smooth w))
  refine (congrArg (fun z : SmoothField => projectedMixed m u z
    (smooth _) (smooth _) (periodic _) (periodic _)) hl).trans ?_
  exact projectedMixed_add_right m u (laplacian v) (laplacian w)
    (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)

theorem mixedA_smul_left (m : ℕ) (u v : SmoothField) (c : ℝ) :
    mixedA m (c • u) v = c • mixedA m u v :=
  projectedMixed_smul_left m u (laplacian v)
    (smooth _) (smooth _) (periodic _) (periodic _) c

theorem mixedA_smul_right (m : ℕ) (u v : SmoothField) (c : ℝ) :
    mixedA m u (c • v) = c • mixedA m u v := by
  have hl : laplacian (c • v) = c • laplacian v :=
    Subtype.ext (negativeLaplacian_smul (smooth v) c)
  refine (congrArg (fun z : SmoothField => projectedMixed m u z
    (smooth _) (smooth _) (periodic _) (periodic _)) hl).trans ?_
  exact projectedMixed_smul_right m u (laplacian v)
    (smooth _) (smooth _) (periodic _) (periodic _) c

theorem kernel_smul (m : ℕ) (u : SmoothField) (c : ℝ)
    (hu : projectedMixed m u (laplacian u) (smooth _) (smooth _) (periodic _) (periodic _) = 0) :
    projectedMixed m ((c • u : SmoothField) : Plane → Plane) (laplacian (c • u))
      (smooth (c • u)) (smooth _) (periodic (c • u)) (periodic _) = 0 := by
  change mixedA m u u = 0 at hu
  change mixedA m (c • u) (c • u) = 0
  rw [mixedA_smul_left,mixedA_smul_right,hu,smul_zero,smul_zero]

/-- A localized planar representative for a smooth periodic velocity.
Two distinct bounds describe its own support ball and the common ball
on which no periodic image overlaps. -/
structure Packet (Y : SmoothField) (c : Plane) (r B : ℝ) where
  value : Plane → Plane
  smooth_value : ContDiff ℝ (⊤ : ℕ∞) value
  support_ball : ∀ p, value p ≠ 0 → ‖p-c‖ ≤ r
  common_bound : r + ‖c‖ ≤ B
  periodic_value : (Y : Plane → Plane) = periodizeVector 1 value
  solenoidal : Y ∈ solenoidalFields

namespace Packet
variable {u v : SmoothField} {c d : Plane} {r s B : ℝ}

theorem support (U : Packet u c r B) :
    tsupport U.value ⊆ Metric.closedBall c r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  exact U.support_ball p hp

theorem compact (U : Packet u c r B) : HasCompactSupport U.value :=
  (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _) U.support

theorem global_bound (U : Packet u c r B) (p : Plane) (hp : U.value p ≠ 0) :
    ‖p‖ ≤ B := by
  have h : ‖p‖ ≤ ‖p-c‖ + ‖c‖ := by simpa using norm_add_le (p-c) c
  exact h.trans ((add_le_add_left (U.support_ball p hp) _).trans U.common_bound)

theorem viscous_support (U : Packet u c r B) (p : Plane) (hp : negativeLaplacian U.value p ≠ 0) :
    ‖p-c‖ ≤ r :=
  U.support (negativeLaplacian_tsupport_subset U.value (subset_tsupport _ hp))

theorem mixedA_zero (U : Packet u c r B) (V : Packet v d s B)
    (m : ℕ) (hperiod : 2*B < 1) (hsep : r+s < ‖c-d‖) : mixedA m u v = 0 := by
  have hV : (laplacian v : Plane → Plane) = periodizeVector 1 (negativeLaplacian V.value) := by
    change negativeLaplacian (v : Plane → Plane) = _
    rw [V.periodic_value,negativeLaplacian_periodize zero_lt_one V.compact V.smooth_value]
  apply projectedMixed_eq_zero_of_stress m u (laplacian v) U.solenoidal
    (negativeLaplacian_divergence v (smooth _) (periodic _) V.solenoidal)
  rw [U.periodic_value,hV]
  exact mixedStress_periodize_eq_zero zero_lt_one hperiod U.global_bound
    (negativeLaplacian_support_bound V.global_bound)
    (disjoint_of_separated U.support_ball V.viscous_support hsep)

theorem mixedA_pair_zero (U : Packet u c r B) (V : Packet v d s B)
    (m : ℕ) (hperiod : 2*B < 1) (hsep : r+s < ‖c-d‖) :
    mixedA m u v = 0 ∧ mixedA m v u = 0 :=
  ⟨U.mixedA_zero V m hperiod hsep, V.mixedA_zero U m hperiod
    (by rw [add_comm,norm_sub_rev d c]; exact hsep)⟩
end Packet

def large_packet {s B : ℝ} (hs : 0 < s) (c : Plane) (hc : 5*s+‖c‖ ≤ B) :
    Packet (large hs c) c (5*s) B where
  value := RadialCutoffs.largeV false s c.1 c.2
  smooth_value := RadialCutoffs.largeV_contDiff false hs c.1 c.2
  support_ball := large_support_centered hs c
  common_bound := hc
  periodic_value := rfl
  solenoidal := large_solenoidal hs c

def seed_packet {R B : ℝ} (hR : 0 < R) (d : Plane) (hd : R+‖d‖ ≤ B) :
    Packet (centeredField hR d) d R B where
  value := translate d (Cutoff.smallW R)
  smooth_value := translate_contDiff d (Cutoff.smallW_contDiff R)
  support_ball := fun p hp => smallW_support_norm hR (p-d) hp
  common_bound := hd
  periodic_value := rfl
  solenoidal := centeredVortex_divergence zero_lt_one hR d

/-- Every superposition of three fields whose three diagonal and six
off-diagonal viscous interactions vanish has the same property. -/
theorem triple_kernel (m : ℕ) (u v w : SmoothField)
    (hu : mixedA m u u = 0) (hv : mixedA m v v = 0) (hw : mixedA m w w = 0)
    (huv : mixedA m u v = 0 ∧ mixedA m v u = 0)
    (huw : mixedA m u w = 0 ∧ mixedA m w u = 0)
    (hvw : mixedA m v w = 0 ∧ mixedA m w v = 0)
    (a b c : ℝ) :
    mixedA m (a • u + b • v + c • w) (a • u + b • v + c • w) = 0 := by
  simp only [mixedA_add_left,mixedA_add_right,mixedA_smul_left,mixedA_smul_right,
    hu,hv,hw,huv.1,huv.2,huw.1,huw.2,hvw.1,hvw.2,smul_zero,add_zero]

/-- For the actual composite, the viscous field belongs to the kernel of
the projected Euler linearization at every Sobolev order. -/
theorem composite_kernel_of_separated (m : ℕ) {s R B : ℝ}
    (hs : 0 < s) (hR : 0 < R) (c d : Plane)
    (hperiod : 2*B < 1) (hlarge : 10*s < 1) (hseed : 2*R < 1)
    (hc : 5*s+‖c‖ ≤ B) (hd : R+‖d‖ ≤ B)
    (_hcc : 10*s < ‖c-(-c)‖)
    (hcd : 5*s+R < ‖c-d‖) (_hnd : 5*s+R < ‖(-c)-d‖) :
    projectedMixed m (composite hs hR c d) (laplacian (composite hs hR c d))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  let U := large_packet hs c hc
  let W := seed_packet hR d hd
  have hUW := U.mixedA_pair_zero W m hperiod hcd
  have hU : mixedA m (large hs c) (large hs c) = 0 := large_kernel m hs hlarge c
  have hW : mixedA m (centeredField hR d) (centeredField hR d) = 0 := seed_kernel m hR hseed d
  change mixedA m (composite hs hR c d) (composite hs hR c d) = 0
  simp only [composite,mixedA_add_left,mixedA_add_right,
    hU,hW,hUW.1,hUW.2,add_zero]

/-- Both summands satisfy the viscous kernel identity used in the
affine linearized return. -/
theorem profile_kernel (m : ℕ) {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (i : Fin 2) :
    projectedMixed m (profile ha i) (laplacian (profile ha i))
      (smooth _) (smooth _) (periodic _) (periodic _) = 0 := by
  fin_cases i
  · exact outerField_kernel m (show 0 < a/2 by positivity) (by linarith) 0
  · apply composite_kernel_of_separated m (B := 2*a)
      (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity)
      (anchor a) (seedCenter a)
    · linarith
    · linarith
    · linarith
    · rw [anchor_norm ha]; linarith
    · linarith [seedCenter_norm_le ha]
    · have h := norm_fst_le (anchor a - (-anchor a))
      change |a-(-a)| ≤ ‖anchor a - (-anchor a)‖ at h
      rw [abs_of_pos (by linarith : 0 < a-(-a))] at h
      linarith
    · have h := norm_fst_le (anchor a - seedCenter a)
      change |a-a/2| ≤ ‖anchor a - seedCenter a‖ at h
      rw [abs_of_pos (by linarith : 0 < a-a/2)] at h
      linarith
    · have h := norm_fst_le ((-anchor a) - seedCenter a)
      change |-a-a/2| ≤ ‖(-anchor a) - seedCenter a‖ at h
      rw [abs_of_neg (by linarith : -a-a/2 < 0)] at h
      linarith

end ControlFoundations.RadialKernel
